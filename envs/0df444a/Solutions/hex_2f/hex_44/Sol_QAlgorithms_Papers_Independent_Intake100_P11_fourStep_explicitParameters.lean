-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.fourStep_explicitParameters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:46:30.599483+00:00
-- url     : https://prove2.me/submissions/107ab060-0833-4998-a56d-1a105e0b2cbc

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF p.5, Eqs.(5)--(6): full product, guarded rational synthesis chart,
existence of a valid chart for every target, and separate all-zero identity.
No 0/0 convention is used to justify the identity example. -/
theorem solution :
    (∀ kappa1 kappa2 kappa3 kappa4 : ℝ,
      elementaryWord [kappa1, kappa2, kappa3, kappa4] =
        !![kappa4 * kappa3 * kappa2 * kappa1 - kappa4 * kappa3 -
              kappa2 * kappa1 - kappa4 * kappa1 + 1,
            kappa4 * kappa3 * kappa2 - kappa4 - kappa2;
            -kappa3 * kappa2 * kappa1 + kappa3 + kappa1,
            -kappa3 * kappa2 + 1]) ∧
    (∀ A : Mat2, IsOneModeSymplectic A →
      (∃ kappa1 : ℝ, A 1 0 - A 1 1 * kappa1 ≠ 0) ∧
      ∀ kappa1 : ℝ, A 1 0 - A 1 1 * kappa1 ≠ 0 →
        let kappa3 := A 1 0 - A 1 1 * kappa1
        let kappa2 := (1 - A 1 1) / kappa3
        let kappa4 := (1 - A 0 0 + A 0 1 * kappa1) / kappa3
        elementaryWord [kappa1, kappa2, kappa3, kappa4] = A) ∧
    elementaryWord [0, 0, 0, 0] = 1 := by
  have prod (u v w z : ℝ) : elementaryWord [u,v,w,z] =
      !![z*w*v*u-z*w-v*u-z*u+1, z*w*v-z-v; -w*v*u+w+u, -w*v+1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elementaryWord, elementary, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨prod, ?_, ?_⟩
  · intro A hA
    unfold IsOneModeSymplectic at hA
    constructor
    · by_cases hc : A 1 0 = 0
      · have hd : A 1 1 ≠ 0 := by
          intro h
          simp [hc, h] at hA
        exact ⟨1, by simpa [hc] using hd⟩
      · exact ⟨0, by simpa using hc⟩
    · intro u hu
      dsimp only
      rw [prod]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num <;> field_simp [hu] <;> grind +ring
  · rw [prod]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
