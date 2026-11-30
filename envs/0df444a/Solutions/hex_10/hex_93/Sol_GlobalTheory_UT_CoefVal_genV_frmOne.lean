-- Prove2me | solution 1 for GlobalTheory.UT.CoefVal.genV_frmOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:06.942107+00:00
-- url     : https://prove2.me/submissions/bbb220ee-baff-4527-9c11-2ec4b93e124f

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_8d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenV
import Definitions.hex_6e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteSublevel
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_UT_CoefVal_exists_genV_frm
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_UT_CoefBasic_prod_line
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_92.hex_dd.Thm_GlobalTheory_UT_CoefVal_hv_of_genV
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CoefVal
open TWM TWO CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} {hϖ : Irreducible ϖ}
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} {hv : ValOver ϖ F v}
namespace GlobalTheory.UT.CoefVal
theorem _root_.solution {k : ℕ} {b : TF (R := V) F ⟶ D.toPre.P.A} {w : Frm D.toPre F k b} (hw : FrmOne w) (hb : b = 1) :
    GenV hϖ hv w 0 := by
  have := sep D
  obtain ⟨r, hr⟩ := exists_genV_frm (hϖ := hϖ) (hv := hv) hw.1
  obtain ⟨c, hc, H⟩ := hv_of_genV hr
  have e := H.cmp D.toPre.P.isLB HV.one (fun U _ h => by rw [prod_line, hb, mul_inv_cancel])
    (fun z J hJ => by simp only [hw.2 z J hJ, Units.val_one])
  rw [hc, AddValuation.map_one] at e
  obtain rfl : r = 0 := by exact_mod_cast e
  exact hr
end GlobalTheory.UT.CoefVal
