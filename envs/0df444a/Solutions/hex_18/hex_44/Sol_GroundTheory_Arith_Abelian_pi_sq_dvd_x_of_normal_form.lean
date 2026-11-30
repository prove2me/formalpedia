-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.pi_sq_dvd_x_of_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:25.693518+00:00
-- url     : https://prove2.me/submissions/b3e2ed26-3708-49c3-b243-f976054ba44f

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_c8.hex_92.Thm_GroundTheory_Arith_Abelian_star_point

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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) (h3 : π ^ 3 ∣ W.a₃) (h4 : π ^ 3 ∣ W.a₄)
    (h6 : π ^ 5 ∣ W.a₆) {x y : 𝒪} (e : W.toAffine.Equation x y) (dx : π ∣ x) (dy : π ∣ y) :
    π ^ 2 ∣ x ∧ π ^ 3 ∣ y := by
  obtain ⟨B₃, hB₃⟩ := h3
  obtain ⟨B₆, hB₆⟩ := h6
  obtain ⟨hx, Y, rfl, hQ⟩ := star_point W hπ h1 h2 (A₃ := π * B₃) (by rw [hB₃]; ring) h4
    (A₆ := π * B₆) (by rw [hB₆]; ring) e dx dy
  refine ⟨hx, ?_⟩
  have hY : π ∣ Y := by
    apply hπ.prime.dvd_of_dvd_pow (n := 2)
    obtain ⟨c, hc⟩ := hQ
    exact ⟨c - B₃ * Y + B₆, by linear_combination hc⟩
  obtain ⟨Y', rfl⟩ := hY
  exact ⟨Y', by ring⟩
end GroundTheory.Arith.Abelian
