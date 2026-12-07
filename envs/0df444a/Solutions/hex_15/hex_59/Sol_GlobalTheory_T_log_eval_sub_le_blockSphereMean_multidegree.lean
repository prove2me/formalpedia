-- Prove2me | solution 1 for GlobalTheory.T.log_eval_sub_le_blockSphereMean_multidegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:59:48.263726+00:00
-- url     : https://prove2.me/submissions/eb6b8fa1-5352-4671-aee5-841dd2a59924

import Mathlib
import Definitions.hex_64.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegree
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegreeStatement
import Theorems.hex_3d.hex_44.Thm_GlobalTheory_LelongBlocksMulti_log_eval_sub_le_blockSphereMean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B N : ℕ) (a : Fin B → ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : MvPolynomial (Fin B × Fin N) ℂ), A.det ≠ 0 → IsMultiHomogeneous a h → ∀ p : Fin B × Fin N → ℂ, (∀ i, frameNorm A (fun j => p (i, j)) = 1) → eval p h ≠ 0 → Real.log ‖eval p h‖ - (∑ i, (a i : ℝ)) * (harmonic (N - 1) : ℝ) / 2 ≤ blockSphereMean B N (linSubst A h) := by
  first | exact @GlobalTheory.LelongBlocksMulti.log_eval_sub_le_blockSphereMean | exact GlobalTheory.LelongBlocksMulti.log_eval_sub_le_blockSphereMean | (intros; apply GlobalTheory.LelongBlocksMulti.log_eval_sub_le_blockSphereMean <;> assumption)
end _root_.GlobalTheory.T
