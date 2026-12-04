-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:06:08.42171+00:00
-- url     : https://prove2.me/submissions/f30467d6-5fe7-48ba-b8fc-bdae49bbd749

import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_72.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsG
import Theorems.hex_42.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_good_pt
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_65.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_pt
import Theorems.hex_b9.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_qk
import Theorems.hex_a6.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_qk
import Theorems.hex_32.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mult_gx
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution : QkExtExistsSt := by
  intro R _ _ D F F' _ _ _ _ f hf k p
  have hj : spMap f ≫ jFK (R := R) F = jFK (R := R) F' := (spMap_comp _ _).symm.trans (congrArg spMap (RingHom.ext hf))
  let ρ : TF (R := R) F' ⟶ TF (R := R) F := Over.homMk (spMap f) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hj))
  obtain ⟨J, hJ⟩ := good_pt D.P.isLB (default : PrimeSpectrum F')
  obtain ⟨q, hy, hb, hv⟩ := exists_qk (F := F') hJ (n := k) p.y (ρ ≫ p.g.b) _ (mult_gx ρ hJ p.g) fun χ =>
    (gx_qk ρ hJ p χ).trans (Ex.ext rfl (congrArg (fun q => val (D.tau p.y χ) q _ J) (hj.trans (Category.id_comp _).symm)))
  refine ⟨q, hy, congrArg (fun q => q.left) hb, fun χ => corr_pt D.P.isLB (fun U _ h => ?_) (q.g.isGen χ)
    (pullGen_isGen _ _ _ _ (p.g.isGen χ) _) hJ ((hv χ).trans ((val_pull hJ _ _ _).trans (by rw [Category.id_comp]; rfl)).symm)⟩
  refine (prod_gt _ χ h).trans (Eq.trans ?_ (prod_gt p.g.b χ fun q => h (ρ.left ≫ q)).symm)
  simp only [← Over.comp_left, MonObj.comp_mul, comp_cP, MonObj.comp_one, hb]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
