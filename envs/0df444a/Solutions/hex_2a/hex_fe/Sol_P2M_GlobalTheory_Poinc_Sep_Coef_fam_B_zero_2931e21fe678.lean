-- Prove2me | solution 1 for P2M_GlobalTheory_Poinc_Sep_Coef_fam_B_zero_2931e21fe678
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:16:44.928837+00:00
-- url     : https://prove2.me/submissions/e7f57571-c3a1-475e-9641-7e880318aaa9

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_CoordToExt_c_zero
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_Poinc_ThetaOne_c_zero
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_e2.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_c_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁)
namespace GlobalTheory.Poinc.Sep.Coef
theorem _root_.solution {T : Over (Sp V₁)} (y : T ⟶ D.P.A) : (fun k => y.left ≫ D.famφB 0 k) =
    ![y.left, y.left, (1 : T ⟶ D.P.A).left, (1 : T ⟶ D.P.A).left] := by
  funext k
  fin_cases k
  · exact Category.comp_id _
  · show (y ≫ (𝟙 D.P.A * (toUnit D.P.A ≫ D.c 0))).left = y.left
    rw [ThetaOne.c_zero, MonObj.comp_one, _root_.mul_one, Category.comp_id]
  · show (y ≫ toUnit D.P.A ≫ D.c 0).left = (1 : T ⟶ D.P.A).left
    rw [ThetaOne.c_zero, MonObj.comp_one, MonObj.comp_one]
  · show (y ≫ (1 : D.P.A ⟶ D.P.A)).left = (1 : T ⟶ D.P.A).left
    rw [MonObj.comp_one]
end GlobalTheory.Poinc.Sep.Coef
