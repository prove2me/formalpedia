-- Prove2me | solution 1 for GlobalTheory.RealWeil.SchurSchwartz.coe_trS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:18.119396+00:00
-- url     : https://prove2.me/submissions/052a0a0d-21fc-4657-b232-a15372da6b61

import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
import Theorems.hex_b9.hex_da.Thm_GlobalTheory_RealWeil_SchurSchwartz_rhoFun_trPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open MeasureTheory Complex
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.SchurSchwartz
variable {l : Type} [Fintype l]
namespace GlobalTheory.RealWeil.SchurSchwartz
theorem _root_.solution (p : EuclideanSpace ℝ l) (g : Sch l) : ⇑(trS p g) = rhoFun (trPt p) ⇑g := by
  funext x
  rw [trS, SchwartzMap.compSubConstCLM_apply, rhoFun_trPt, sub_neg_eq_add]
end GlobalTheory.RealWeil.SchurSchwartz
