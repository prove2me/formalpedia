-- Prove2me | solution 1 for GroundTheory.PAdicHodge.intervalIntegrable_apfIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:05.006149+00:00
-- url     : https://prove2.me/submissions/2360ad10-f10b-4e4b-b96d-d0e36ba8ff71

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_4c.hex_f8.Thm_GroundTheory_PAdicHodge_apfIndex_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  (L : IntermediateField K Ω)
variable {K Ω L}
variable [IsGalois K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (hL : IsAPF K Ω L) (a b : ℝ) :
    IntervalIntegrable (fun w ↦ (apfIndex K Ω L w : ℝ)) MeasureTheory.volume a b :=
  (Monotone.intervalIntegrable (fun _ _ h ↦ by exact_mod_cast apfIndex_mono hL h))
end GroundTheory.PAdicHodge
