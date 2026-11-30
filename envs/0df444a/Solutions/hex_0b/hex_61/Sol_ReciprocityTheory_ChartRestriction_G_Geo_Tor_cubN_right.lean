-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.cubN_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:10:26.701853+00:00
-- url     : https://prove2.me/submissions/4e7822e6-1035-428d-8da0-76015c5a824f

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {θ : A → A → A → U} (h : IsCub θ) {k : ℕ} {x : A} (hx : x ^ k = 1) (z y : A) :
    cubN θ k 1 x (z * y) * θ x z y ^ k = cubN θ k 1 x z * cubN θ k 1 x y := by
  have cyc : ∀ p q r, θ r p q = θ p q r := fun p q r => (h.s01 r p q).trans (h.s12 p r q)
  have key : ∀ a, θ a x (z * y) * θ x z y = θ a x z * θ a x y * (θ (a * x) z y * (θ a z y)⁻¹) := by
    intro a
    have c1 := h.coc x z y a
    have c2 := h.coc a x z y
    rw [← cyc x z a, ← cyc (x * z) y a, ← cyc x (z * y) a, ← cyc z y a] at c1
    rw [← _root_.mul_assoc, eq_mul_inv_iff_mul_eq]
    calc θ a x (z * y) * θ x z y * θ a z y = θ a x (z * y) * θ a z y * θ x z y := mul_right_comm _ _ _
      _ = θ a (x * z) y * θ a x z * θ x z y := by rw [← c1]
      _ = θ a x z * (θ a (x * z) y * θ x z y) := by rw [mul_comm (θ a (x * z) y) (θ a x z), _root_.mul_assoc]
      _ = θ a x z * (θ (a * x) z y * θ a x y) := by rw [← c2]
      _ = θ a x z * θ a x y * θ (a * x) z y := by rw [mul_comm (θ (a * x) z y) (θ a x y), _root_.mul_assoc]
  have htel : ∏ i ∈ Finset.range k, (θ (x ^ i * x) z y * (θ (x ^ i) z y)⁻¹) = 1 := by
    have := Finset.prod_range_div (fun i => θ (x ^ i) z y) k
    simp only [pow_succ, div_eq_mul_inv] at this
    rw [this, hx, pow_zero, mul_inv_cancel]
  have hG : θ x z y ^ k = ∏ _i ∈ Finset.range k, θ x z y := by simp
  unfold cubN
  simp only [_root_.one_mul]
  rw [hG, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => key (x ^ i)), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, htel, _root_.mul_one]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
