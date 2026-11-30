-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_mulHom_ext_9cb47ccc5593
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:56.549727+00:00
-- url     : https://prove2.me/submissions/3d4a9402-60ed-40bc-8ced-01006ce1e81f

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
namespace GroundTheory.Heights₂.Theta.IsWeilCell
theorem _root_.solution (hΩ : IsWeilCell Ω) {Φ Ψ : G →ₙ* M} (h : ∀ x ∈ Ω, Φ x = Ψ x) : Φ = Ψ := by
  ext g
  obtain ⟨x, hx, y, hy, rfl⟩ : g ∈ Ω * Ω := by rw [hΩ.mul_self_eq_univ]; trivial
  rw [map_mul, map_mul, h x hx, h y hy]
end GroundTheory.Heights₂.Theta.IsWeilCell
