-- Prove2me | solution 1 for PI.AprimeInfW.exp_blk_mul_proj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:50.722895+00:00
-- url     : https://prove2.me/submissions/398bf3ac-4fcf-44df-bd5b-c3a3fee7bc24

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Theorems.hex_95.hex_ff.Thm_PI_AprimeInfW_exp_mul_of_mul_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}
theorem solution (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, (i ∉ S ∨ j ∉ S) → M i j = 0) :
    NormedSpace.exp M * Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) =
      Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) := by
  apply exp_mul_of_mul_eq_zero
  ext a b
  rw [Matrix.mul_diagonal]
  by_cases hb : b ∈ S
  · simp [hb]
  · simp [hb, hM a b (Or.inr hb)]
