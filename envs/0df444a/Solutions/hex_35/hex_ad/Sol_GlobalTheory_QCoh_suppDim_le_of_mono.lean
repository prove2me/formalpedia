-- Prove2me | solution 1 for GlobalTheory.QCoh.suppDim_le_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:01:19.180809+00:00
-- url     : https://prove2.me/submissions/a9ff8bec-ee49-4b5c-b776-1236f9c7e6fd

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_QCoh_support_subset_of_mono
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_QCoh_suppDim_le_of_support_subset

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
namespace GlobalTheory.QCoh
theorem _root_.solution (φ : F ⟶ G) [Mono φ] : suppDim F ≤ suppDim G :=
  suppDim_le_of_support_subset (support_subset_of_mono φ)
end GlobalTheory.QCoh
