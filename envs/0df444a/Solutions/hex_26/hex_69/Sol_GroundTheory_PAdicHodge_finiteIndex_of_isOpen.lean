-- Prove2me | solution 1 for GroundTheory.PAdicHodge.finiteIndex_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:13.790512+00:00
-- url     : https://prove2.me/submissions/317b52b0-6a5a-4444-b936-2f4576c41335

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper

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
theorem _root_.solution (H : Subgroup Gal(Ω/K)) (h : IsOpen (H : Set Gal(Ω/K))) :
    H.FiniteIndex := by
  have := Subgroup.quotient_finite_of_isOpen H h
  exact Subgroup.finiteIndex_of_finite_quotient
end GroundTheory.PAdicHodge
