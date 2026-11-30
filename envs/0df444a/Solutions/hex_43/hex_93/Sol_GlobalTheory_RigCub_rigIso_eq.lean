-- Prove2me | solution 1 for GlobalTheory.RigCub.rigIso_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:29.218959+00:00
-- url     : https://prove2.me/submissions/0ce91638-a7cb-4ec4-9bd6-96ba64c3ee71

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_0b.hex_a5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartFrameTrA
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_a8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidifiedIsoMapsCubicalGenerator
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_RigCub_cover_of_isLB
import Theorems.hex_8c.hex_d2.Thm_GlobalTheory_RigCub_div_cover
import Theorems.hex_98.hex_77.Thm_GlobalTheory_RigCub_unit_eq_one_of_local
import Theorems.hex_10.hex_56.Thm_GlobalTheory_RigCub_linCombIso_punit
import Theorems.hex_cd.hex_62.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ChartFrameTrA_exists_ratio_gen
import Theorems.hex_2c.hex_f6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ChartFrameTrA_unit_eq_one_of_eSec
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open TopologicalSpace Opposite Formalism.MainNotions.ModuliIntegralCharts.H1.ChartFrameTrA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RigCub
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.RigCub
theorem _root_.solution (hGF : GlobalFnsSt) {S S' : Scheme.{0}} {t' : SAB H S'} {t : SAB H S} {f : S' ⟶ S}
    (m : SABMap t' t f) (hab : IsAbelianScheme t'.G) {w w₀ : LB.Iso t'.PP.L (t.PP.L.pull m.φ)}
    (hw : RigIso m w) (hw₀ : w₀.IsGen)
    (hr₀ : LB.Gen.Maps (LB.linCombIso w₀ (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (m.cm.rigPull t.PP.L t.PP.rig)) : w = w₀ := by
  have hLp : (t.PP.L.pull m.φ).IsLB := ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB t.PP.L t.PP.isLB _ _
  obtain ⟨u, hu⟩ := exists_ratio_gen (div_cover hLp t'.PP.isLB) hw.1 hw₀
  suffices hu1 : u = 1 by
    cases w
    cases w₀
    congr 1
    funext p
    exact (hu p).trans (by rw [hu1, map_one, _root_.one_mul])
  apply unit_eq_one_of_eSec hGF t'.G hab u
  have hA : ((t'.PP.L).pull (eSec t'.G)).IsLB := ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB t'.PP.L t'.PP.isLB _ _
  have hB : ((t.PP.L.pull m.φ).pull (eSec t'.G)).IsLB := ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB _ hLp _ _
  have hloc : ∀ p : ((t.PP.L.pull m.φ).pull (eSec t'.G)).ι × ((t'.PP.L).pull (eSec t'.G)).ι,
      res (le_top : ((t.PP.L.pull m.φ).pull (eSec t'.G)).U p.1 ⊓ ((t'.PP.L).pull (eSec t'.G)).U p.2 ≤ ⊤)
        (pullU (eSec t'.G) ⊤ u : Γ((𝟙_ (Over S')).left, ⊤)ˣ) = 1 := by
    rintro ⟨p1, p2⟩
    have e3 := mul_right_cancel ((hw.2 (p1, p2)).symm.trans (hr₀ (p1, p2)))
    have e3' := (linCombIso_punit w (eSec t'.G) (p1, p2)).symm.trans (e3.trans (linCombIso_punit w₀ (eSec t'.G) (p1, p2)))
    have hu' : ∀ a b, w.s (a, b) = res le_top u * w₀.s (a, b) := fun a b => hu (a, b)
    rw [hu', map_mul] at e3'
    have e5 := mul_right_cancel (((map_mul _ _ _).symm.trans e3').trans (_root_.one_mul _).symm)
    rw [ReciprocityTheory.ChartRestriction.G.DVR.pullU_res] at e5
    exact (ReciprocityTheory.ChartRestriction.G.DVR.res_res' _ _ _).symm.trans e5
  have hv1 := unit_eq_one_of_local _ (fun y => by
      obtain ⟨p1, hp1⟩ := cover_of_isLB hB y
      obtain ⟨p2, hp2⟩ := cover_of_isLB hA y
      exact ⟨(p1, p2), hp1, hp2⟩) (pullU (eSec t'.G) ⊤ u : Γ((𝟙_ (Over S')).left, ⊤)ˣ) hloc
  exact congrArg Units.val hv1
end GlobalTheory.RigCub
