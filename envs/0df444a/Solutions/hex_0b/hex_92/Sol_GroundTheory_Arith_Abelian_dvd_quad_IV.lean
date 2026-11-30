-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.dvd_quad_IV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:34:25.215814+00:00
-- url     : https://prove2.me/submissions/a86b169b-26d8-4efe-919a-bfe82048a3f6

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π * A₃)
    (h4 : π ^ 2 ∣ W.a₄) (h6 : W.a₆ = π ^ 2 * A₆) {x y Y : 𝒪} (e : W.toAffine.Equation x y)
    (dx : π ∣ x) (hy : y = π * Y) : π ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₄, hA₄⟩ := h4
  obtain ⟨X, rfl⟩ := dx
  subst hy
  rw [equation_iff, hA₁, hA₂, h3, hA₄, h6] at e
  have hπ0 : π ^ 2 ≠ 0 := pow_ne_zero _ hπ.ne_zero
  refine ⟨X ^ 3 + A₂ * X ^ 2 + A₄ * X - A₁ * X * Y, mul_left_cancel₀ hπ0 ?_⟩
  linear_combination e
end GroundTheory.Arith.Abelian
