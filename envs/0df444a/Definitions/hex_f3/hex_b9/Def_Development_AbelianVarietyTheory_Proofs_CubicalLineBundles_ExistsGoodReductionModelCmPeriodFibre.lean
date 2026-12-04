-- Prove2me | Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:08:46.123412+00:00
-- url     : https://prove2.me/theorems/f3b98d6b-64fd-57b2-b892-63713a2ce041
-- title:
--   Exists Good Reduction Model Cm Period Fibre
-- statement:
--   Definitions and structural lemmas for Exists Good Reduction Model Cm Period Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGoodReductionModelCmPeriodFibre.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriodStatement
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllMapCancelAndSabMapCancel
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriodStatement
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyExtendsOverDedekindDomainStatement
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyDescendsToNumberFieldStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_05.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfObj
import Definitions.hex_78.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTripleExtendsOfCurveHomomorphismsStatement
import Definitions.hex_78.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullbackStatement
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_1b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLatticeStatement
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_CM_EllConj_barK_wK_add
import Theorems.hex_c6.hex_c7.Thm_GlobalTheory_CM_EllConj_isLieComb_one_sub
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_CM_EllConj_lbIso_of_adj
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM.PeriodModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def twist {R : Type} [CommRing R] {ω : R} (C : Ell H R ω) (b : Bool) : Ell H R (cond b ω (1 - ω)) where
  P := C.P
  dim := C.dim
  act := cond b C.act (Serre.comapAct C.act (EllConj.barK H))
  v := C.v
  basis := C.basis
  eig := by
    cases b
    · exact EllConj.isLieComb_one_sub C.v (C.basis.1 0) ω (C.act.act (wK H)) _
        (by
          show C.act.act (EllConj.barK H (wK H)) * C.act.act (wK H) = _
          rw [← C.act.add, EllConj.barK_wK_add, C.act.one]) C.eig
    · exact C.eig
  adj := by
    cases b
    · exact fun x y h => C.adj _ _ (congrArg H.bar h)
    · exact C.adj
  prim := by
    cases b
    · exact LBIso.trans C.P.isLB (DVR.linComb_isLB _ C.P.isLB _ _) (DVR.linComb_isLB _ C.P.isLB _ _) C.prim
        (EllConj.lbIso_of_adj C.P.isLB
          (C.adj (EllConj.barK H (wK H)) (wK H) (GlobalTheory.HostModel.bar_bar H _).symm))
    · exact C.prim
end GlobalTheory.CM.PeriodModel
end


