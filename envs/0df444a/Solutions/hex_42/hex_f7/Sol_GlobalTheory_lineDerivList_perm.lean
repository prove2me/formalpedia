-- Prove2me | solution 1 for GlobalTheory.lineDerivList_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T23:25:42.24972+00:00
-- url     : https://prove2.me/submissions/ec714780-480d-4d26-96df-1a1bb7146a4c

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LineDerivListEqIteratedFDeriv
import Theorems.hex_78.hex_49.Thm_GlobalTheory_analyticAt_lineDerivList
import Theorems.hex_d3.hex_17.Thm_GlobalTheory_lineDerivList_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable [CompleteSpace V]
namespace GlobalTheory
theorem _root_.solution {F : E → V} {a : E} (h : AnalyticAt 𝕜 F a) {l₁ l₂ : List E}
    (hl : l₁.Perm l₂) : lineDerivList 𝕜 l₁ F a = lineDerivList 𝕜 l₂ F a := by
  induction hl generalizing a with
  | nil => rfl
  | cons v _ ih =>
    refine Filter.EventuallyEq.lineDeriv_eq ?_
    filter_upwards [h.eventually_analyticAt] with z hz
    exact ih hz
  | swap v w l => exact lineDerivList_swap (analyticAt_lineDerivList h l) w v
  | trans _ _ ih₁ ih₂ => exact (ih₁ h).trans (ih₂ h)
end GlobalTheory
