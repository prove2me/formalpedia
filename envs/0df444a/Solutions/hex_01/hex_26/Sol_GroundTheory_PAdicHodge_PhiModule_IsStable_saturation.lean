-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsStable.saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:24.078516+00:00
-- url     : https://prove2.me/submissions/2048141a-8398-4e85-81b4-ecb1eb5e1d71

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub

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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsStable
theorem _root_.solution [IsDomain R] {Φ : M →ₛₗ[φ] M} {N : Submodule R M} (h : IsStable Φ N)
    (hφ : Function.Injective φ) : IsStable Φ (saturation N) := by
  rintro x ⟨r, hr, hx⟩
  refine ⟨φ r, fun h0 => hr (hφ (by rw [h0, map_zero])), ?_⟩
  rw [← Φ.map_smulₛₗ]
  exact h _ hx
end IsStable
end GroundTheory.PAdicHodge.PhiModule
