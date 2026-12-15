-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.entangling_cloner
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:53:59.852422+00:00
-- url     : https://prove2.me/submissions/32f853f5-cedf-4626-929d-b1dea448d790
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53
import Theorems.hex_ae.hex_af.Thm_QAlgorithms_Papers_Independent_Intake100_P53_squeezing_parameter_realization
import Theorems.hex_b8.hex_b9.Thm_QAlgorithms_Papers_Independent_Intake100_P53_cloner_realization

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (kappa eta r gamma : ℝ) (hk : 0 < kappa)
    (he : 0 < eta) (he1 : eta < 1) (hr : 0 ≤ r) :
    (∀ delta : ℝ, 0 ≤ delta → ∃ r0 : ℝ, 0 ≤ r0 ∧
      delta = 2 * (1 - eta) * Real.sinh r0 ^ 2) ∧
    let P : CoherentHeterodyneParameters := ⟨kappa, eta, 2 * (1 - eta) * Real.sinh r ^ 2,
      hk, he, he1.le, mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he1.le)) (sq_nonneg _)⟩
    ∀ alpha : ℂ,
      (∀ z, clonerVector eta r gamma alpha z = clonerCoefficient eta r gamma alpha z) ∧
      ‖clonerVector eta r gamma alpha‖ = 1 ∧
      ∀ m n : ℕ,
        Summable (fun z : ℕ × ℕ => clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) ∧
        (∑' z : ℕ × ℕ, clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) =
          receivedState P alpha (fockKet n) m := by
  constructor
  · exact squeezing_parameter_realization eta he he1
  · exact cloner_realization kappa eta r gamma hk he he1 hr

end
