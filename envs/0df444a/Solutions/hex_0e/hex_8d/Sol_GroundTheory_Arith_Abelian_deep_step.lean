-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.deep_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:01.295996+00:00
-- url     : https://prove2.me/submissions/d2668783-6861-4af8-aec1-5fb667dd3d5a

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar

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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {j m : ℕ} (hm : m + 1 ≤ j) (hS : StageY π j W) {X Y : 𝒪}
    (e : W.toAffine.Equation (π ^ m * X) (π ^ m * Y)) (hX3 : π ^ 2 ∣ π ^ m * X ^ 3) :
    π ∣ X ∧ π ∣ Y := by
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂, hA₂'⟩, h3, h4, h6⟩ := hS
  obtain ⟨B₃, hB₃⟩ := (pow_dvd_pow π (by omega : m + 1 ≤ j)).trans h3
  obtain ⟨B₄, hB₄⟩ := (pow_dvd_pow π (by omega : m + 2 ≤ j + 1)).trans h4
  obtain ⟨B₆, hB₆⟩ := (pow_dvd_pow π (by omega : 2 * m + 2 ≤ 2 * j)).trans h6
  obtain ⟨c, hc⟩ := hX3
  rw [equation_iff, hA₁, hA₂, hB₃, hB₄, hB₆] at e
  have hπm : π ^ (2 * m) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hY : π ∣ Y ^ 2 := ⟨-A₁ * X * Y - B₃ * Y + π * c + A₂ * X ^ 2 + π * B₄ * X + π * B₆,
    mul_left_cancel₀ hπm (by linear_combination e + π ^ (2 * m) * hc)⟩
  obtain ⟨Y', rfl⟩ := hπ.prime.dvd_of_dvd_pow hY
  refine ⟨?_, dvd_mul_right _ _⟩
  have hπm1 : π ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hAX : π ∣ A₂ * X ^ 2 := ⟨Y' ^ 2 + A₁ * X * Y' + B₃ * Y' - c - B₄ * X - B₆,
    mul_left_cancel₀ hπm1 (by linear_combination -e - π ^ (2 * m) * hc)⟩
  rcases hπ.prime.dvd_or_dvd hAX with h | h
  · exact absurd h hA₂'
  · exact hπ.prime.dvd_of_dvd_pow h
end GroundTheory.Arith.Abelian
