import Gaps

namespace Nath

/-- At any stride divisible by the factorial of the prime cutoff, arbitrarily
late progressions of any finite length consist of composite values that have
no prime divisor at or below the cutoff. -/
theorem rough_composite_progressions (D length stride B : ℕ)
    (hD : D.factorial ∣ stride) :
    ∃ k > B, ∀ i : ℕ, i < length →
      (¬ (a (k + i * stride)).Prime) ∧
      (∀ p : ℕ, p.Prime → p ≤ D → ¬ p ∣ a (k + i * stride)) := by
  let cutoff := D.factorial + length * stride
  let shift := (B + 1) * D.factorial * (a cutoff).factorial
  let k := shift + D.factorial
  have hF := Nat.factorial_pos D
  have hCF := Nat.factorial_pos (a cutoff)
  have hlow := Nat.le_mul_of_pos_right (B + 1) hF
  have hshift := Nat.le_mul_of_pos_right ((B + 1) * D.factorial) hCF
  have hk : B < k := by dsimp [k, shift]; omega
  have hshpos : 0 < shift := by dsimp [shift]; positivity
  have hperiod : D.factorial ∣ shift := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨k, hk, fun i hi ↦ ?_⟩
  let j := D.factorial + i * stride
  have hj : 0 < j := by dsimp [j]; omega
  have hjle : j ≤ cutoff := Nat.add_le_add_left (Nat.mul_le_mul_right stride hi.le) _
  have h1 : (a j).totient ∣ shift := by
    apply dvd_trans ?_ (dvd_mul_left _ _)
    exact Nat.dvd_factorial (Nat.totient_pos.mpr (by unfold a; positivity))
      ((Nat.totient_le _).trans (growing.monotone hjle))
  have hh : k + i * stride = shift + j := by simp [k, j, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · intro hp
    have hdp : a j ∣ a (shift + j) := repeat_dvd hj h1
    rw [hh] at hp
    rcases (Nat.dvd_prime hp).mp hdp with he | he
    · have hge : 6 ≤ a j := Nat.le_add_left _ _
      omega
    · exact (growing (show j < shift + j by omega)).ne he
  · have hd : D.factorial ∣ k + i * stride :=
      dvd_add (dvd_add hperiod (dvd_refl _)) (dvd_mul_of_dvd_right hD _)
    exact rough D _ (by omega) hd

/-- Whole rough composite blocks occur consecutively on the grid of
positive multiples of the factorial of the cutoff. -/
theorem rough_composite_factorial_grid (D length B : ℕ) :
    ∃ k > B, ∀ i : ℕ, i < length →
      ¬ (a (k + i * D.factorial)).Prime ∧
      ∀ p : ℕ, p.Prime → p ≤ D → ¬ p ∣ a (k + i * D.factorial) :=
  rough_composite_progressions D length D.factorial B (dvd_refl _)

end Nath

#print axioms Nath.rough_composite_progressions
#print axioms Nath.rough_composite_factorial_grid
