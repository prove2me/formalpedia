-- Prove2me | Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:49.96999+00:00
-- url     : https://prove2.me/theorems/20117612-8feb-5dae-850d-82f61897ea12
-- title:
--   App LESurjective
-- statement:
--   Definitions and structural lemmas for App LESurjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/AppLESurjective.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
namespace GlobalTheory.VeryAmpleCharts
variable {X Y : Scheme.{0}} (L : LB X) (N : ℕ) {u : Y ⟶ X} {ψ : X ⟶ Y} (hψ : ψ ≫ u = 𝟙 X)
abbrev tens (u : Y ⟶ X) : LB Y := LB.LinComb L (K := Fin N) (fun _ => u) (fun _ => 1)
include hψ in
theorem chart_le (J : PUnit → L.ι) :
    (lbPow L N).U J ≤ ψ ⁻¹ᵁ (tens L N u).U (fun _ => J PUnit.unit) := fun y hy =>
  Set.mem_iInter.2 fun _ => (congrArg (fun q : X ⟶ X => q y ∈ L.U (J PUnit.unit)) hψ).mpr
    (Set.mem_iInter.1 hy PUnit.unit)
def move (s : (tens L N u).Sec) : (lbPow L N).Sec where
  f J := (ψ.appLE _ _ (chart_le L N hψ J)).hom (s.f (fun _ => J PUnit.unit))
  compat J J' := fn_ext fun y hy => by
    have h₁ := chart_le L N hψ J hy.1
    have h₂ := chart_le L N hψ J' hy.2
    have e := sec_trans s ψ y h₁ h₂
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_appLE ψ _ _ _ (𝟙 X) y hy.1,
      gs_appLE ψ _ _ _ (𝟙 X) y hy.2, Category.id_comp, gs_unit _ y _ hy]
    refine e.trans (congrArg₂ (· * ·) (congrArg Units.val ?_) rfl)
    refine Eq.trans ?_ (gm_linComb L (K := PUnit) (fun _ => 𝟙 X) (fun _ => (N : ℤ)) (𝟙 X) y J J' hy.1 hy.2).symm
    simp only [trF, hψ, zpow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_unique,
      zpow_natCast, Category.comp_id]
end GlobalTheory.VeryAmpleCharts
namespace GlobalTheory
open VeryAmpleCharts
end GlobalTheory


