-- Prove2me | solution 1 for GlobalTheory.LocFinIso.toEndD_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:45.493596+00:00
-- url     : https://prove2.me/submissions/fb89bfc4-504a-4243-9594-bea773422d4f

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocFinIso
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D)
namespace GlobalTheory.LocFinIso
theorem _root_.solution
    (g : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)]
      (repD ρ D K h1 hmul hst).asModule) (u : D) :
    toEndD ρ D K h1 hmul hst g u =
      (repD ρ D K h1 hmul hst).asModuleEquiv (g ((repD ρ D K h1 hmul hst).asModuleEquiv.symm u)) := rfl
end GlobalTheory.LocFinIso
