-- Prove2me | solution 1 for GroundTheory.ProfCoh.decompHom_comp_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:19.713289+00:00
-- url     : https://prove2.me/submissions/bf5f2e0c-b036-4b7b-87b5-abec4d69a6f2

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {K E Kv Ωv : Type u} [Field K] [Field E] [Field Kv] [Field Ωv] [Algebra K E]
  [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
namespace GroundTheory.ProfCoh
theorem _root_.solution [Normal K E] (ι : E →ₐ[K] Ωv) (N : IntermediateField K E) [Normal K N] :
    decompHom Kv (ι.comp N.val) = (AlgEquiv.restrictNormalHom N).comp (decompHom Kv ι) := by
  ext σ x
  apply ι.injective
  change (ι.comp N.val) (decompHom Kv (ι.comp N.val) σ x) =
    ι ((AlgEquiv.restrictNormalHom N (decompHom Kv ι σ) x : N) : E)
  rw [decompHom_apply, AlgEquiv.restrictNormalHom_apply, decompHom_apply]
  rfl
end GroundTheory.ProfCoh
