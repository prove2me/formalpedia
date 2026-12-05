-- Prove2me | solution 1 for GlobalTheory.UAut.dop_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:30.7129+00:00
-- url     : https://prove2.me/submissions/d1d73c9d-49ad-41dc-bb40-ca766cc69433

import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Theorems.hex_39.hex_70.Thm_GlobalTheory_UAut_foldr_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]
theorem solution (z : List (ℝ → GAd σ J) →₀ ℂ) (a : ℂ) (f : GAd σ J → ℂ) : dop z (a • f) = a • dop z f := by
  funext g
  simp only [dop, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, foldr_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring
