-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FieldOfNorms.equivFam_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:04:52.787491+00:00
-- url     : https://prove2.me/submissions/7c6df420-024e-495e-aa8d-dd01b21f1eba

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
open GroundTheory.PAdicHodge.FieldOfNorms
namespace GroundTheory.PAdicHodge.FieldOfNorms
theorem _root_.solution : equivFam K Ω L (1 : FieldOfNorms K Ω L) = 1 :=
  (equivFam K Ω L).apply_symm_apply _
end GroundTheory.PAdicHodge.FieldOfNorms
