-- Prove2me | solution 1 for GlobalTheory.T.bounded_integral_matrices_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:39:46.593492+00:00
-- url     : https://prove2.me/submissions/f6fe4c04-058a-4d33-a400-4aca06527104

import Mathlib
import Definitions.hex_9f.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedIntegralMatricesFinite
import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_45.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedIntegralMatricesFiniteStatement
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_CompanionTheory_CFin_matrices_bounded_denominator_finite
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], IsTotallyReal F → ∀ {ι : Type} [Finite ι] (d : ℕ) (B : ℝ), 0 < d → {N : Matrix ι ι E | (∀ u v, IsIntegral ℤ ((d : E) * N u v)) ∧ ∀ (w : InfinitePlace F) (τ : EmbOver E w) (u v : ι), ‖τ.1 (N u v)‖ ≤ B}.Finite := by
  first | exact @GlobalTheory.CompanionTheory.CFin.matrices_bounded_denominator_finite | exact GlobalTheory.CompanionTheory.CFin.matrices_bounded_denominator_finite | (intros; apply GlobalTheory.CompanionTheory.CFin.matrices_bounded_denominator_finite <;> assumption)
end _root_.GlobalTheory.T
