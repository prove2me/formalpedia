-- Prove2me | solution 1 for GlobalTheory.T.exists_common_denominator_span_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:10.888383+00:00
-- url     : https://prove2.me/submissions/35465981-e64e-4f41-b022-2554530c162f

import Mathlib
import Definitions.hex_ab.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSpanCommonDenominator
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_cd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSpanCommonDenominatorStatement
import Theorems.hex_7a.hex_45.Thm_GlobalTheory_det_span_common_denominator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (d : ℕ) (β : Module.Basis (Fin d) F V) (M : Submodule (𝓞 F) V), M.FG → ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y ∈ Submodule.span (𝓞 F) {y | ∃ w : Fin d → V, (∀ i, w i ∈ M) ∧ y = β.det w}, c • y ∈ (1 : Submodule (𝓞 F) F) := by
  first | exact @GlobalTheory.det_span_common_denominator | exact GlobalTheory.det_span_common_denominator | (intros; apply GlobalTheory.det_span_common_denominator <;> assumption)
end _root_.GlobalTheory.T
