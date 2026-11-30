-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:44:31.733003+00:00
-- url     : https://prove2.me/submissions/9a7d9f1f-b4e4-408c-9268-d5f5b0265410

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
open GroundTheory.Heights₂.Theta.IsWeilCell
variable {G : Type*} [Group G] {Ω : Set G}
variable {M : Type*} [Semigroup M] {R : G → M}
variable {N : Type*} [Monoid N] {S : G → N}
namespace GroundTheory.Heights₂.Theta.IsWeilCell
theorem _root_.solution (hΩ : IsWeilCell Ω) (hS : IsMulOn Ω S) {x₀ : G}
    (hx₀ : x₀ ∈ Ω) (hu : IsUnit (S x₀)) {x : G} (hx : x ∈ Ω) :
    hΩ.extendMonoidHom hS hx₀ hu x = S x :=
  hΩ.extend_apply_of_mem hS hx
end GroundTheory.Heights₂.Theta.IsWeilCell
