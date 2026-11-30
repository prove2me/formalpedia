-- Prove2me | solution 1 for GlobalTheory.QCoh.closure_assPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:51.040208+00:00
-- url     : https://prove2.me/submissions/27b8d8d9-4e6d-4684-ac0b-fdb2d512aab6

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_QCoh_isClosed_support
import Theorems.hex_95.hex_4f.Thm_GlobalTheory_QCoh_assPoints_subset_support
import Theorems.hex_9f.hex_8d.Thm_GlobalTheory_QCoh_exists_mem_assPoints_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
variable [IsLocallyNoetherian X]
variable (F)
namespace GlobalTheory.QCoh
theorem _root_.solution [IsFiniteQC F] : closure (assPoints F) = support F := by
  refine ((isClosed_support F).closure_subset_iff.2 (assPoints_subset_support F)).antisymm
    fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := exists_mem_assPoints_specializes hx
  exact hyx.mem_closed isClosed_closure (subset_closure hy)
end GlobalTheory.QCoh
