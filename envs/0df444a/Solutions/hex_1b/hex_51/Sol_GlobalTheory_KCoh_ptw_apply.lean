-- Prove2me | solution 1 for GlobalTheory.KCoh.ptw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:12.152847+00:00
-- url     : https://prove2.me/submissions/38b9017f-f70a-4d0f-bf36-2b06f235e93f

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KCoh
variable {R : Type*} [CommRing R] {G : Type*} [Group G]
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
namespace GlobalTheory.KCoh
theorem _root_.solution (S : Type*) (β : M →ₗ[R] M' →ₗ[R] M'') (f : S → M) (f' : S → M') (s : S) :
    ptw S β f f' s = β (f s) (f' s) := rfl
end GlobalTheory.KCoh
