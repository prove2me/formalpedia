-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.coeff_single_subst_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:12:58.724142+00:00
-- url     : https://prove2.me/submissions/94cb9f6e-35cb-4661-a689-ff75a6c3d7da

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_71.hex_44.Thm_GroundTheory_LocalField_FormalGroup_le_order_subst_sub_subst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [DecidableEq τ] {G : MvPowerSeries (Fin 2) R} {c₀ c₁ : R}
    (hG : (2 : ℕ∞) ≤ MvPowerSeries.order (G - (MvPowerSeries.C c₀ * MvPowerSeries.X 0 +
      MvPowerSeries.C c₁ * MvPowerSeries.X 1)))
    {a b : MvPowerSeries τ R} (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) (i : τ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.subst ![a, b] G) =
      c₀ * MvPowerSeries.coeff (Finsupp.single i 1) a +
        c₁ * MvPowerSeries.coeff (Finsupp.single i 1) b := by
  have hab := GroundTheory.LocalField.FormalGroup.hasSubst_pair ha hb
  set H := G - (MvPowerSeries.C c₀ * MvPowerSeries.X 0 + MvPowerSeries.C c₁ * MvPowerSeries.X 1)
  have hGH : G = MvPowerSeries.C c₀ * MvPowerSeries.X 0 + MvPowerSeries.C c₁ * MvPowerSeries.X 1 +
      H := by simp [H]
  have h2 : (2 : ℕ∞) ≤ MvPowerSeries.order (MvPowerSeries.subst ![a, b] H) := by
    have := GroundTheory.LocalField.FormalGroup.le_order_subst_sub_subst (f := H) (g := 0) hab
      (fun j => by fin_cases j <;> simp [ha, hb]) (by simpa using hG)
    rwa [← MvPowerSeries.subst_sub hab, sub_zero] at this
  rw [hGH, ← MvPowerSeries.coe_substAlgHom hab]
  simp only [map_add, map_mul, MvPowerSeries.coe_substAlgHom hab, MvPowerSeries.subst_X hab,
    MvPowerSeries.subst_C]
  rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by simp) h2), add_zero,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
  simp
end GroundTheory.Arith.Abelian
