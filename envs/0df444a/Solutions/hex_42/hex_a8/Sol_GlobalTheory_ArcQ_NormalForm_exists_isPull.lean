-- Prove2me | solution 1 for GlobalTheory.ArcQ.NormalForm.exists_isPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:43.850765+00:00
-- url     : https://prove2.me/submissions/0ac09ea6-bda1-47d1-9a34-3df0c4d291c4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangularStatement
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_db.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMulStatement
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_FormalPoint_val_s_add
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_88.hex_56.Thm_P2M_GlobalTheory_CompletePoint_prod_gt_T_c59e414e56f6
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.NormalForm
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Spec (CommRingCat.of R))}
namespace GlobalTheory.ArcQ.NormalForm
theorem _root_.solution (k : T' ⟶ T) (g : GtPt D T) : ∃ g' : GtPt D T', GtPt.IsPull k.left g g' := by
  have vv : ∀ χ y J, Good D.P.L y J → val (LB.pullGen D.P.L _ _ (g.s χ) k.left) (𝟙 _) y J =
      val (g.s χ) k.left y J := fun χ y J hJ => (val_pull hJ _ _ _).trans (by rw [Category.id_comp])
  obtain ⟨g', hb, hv⟩ := exists_pt (k ≫ g.b) (fun χ => LB.pullGen D.P.L _ _ (g.s χ) k.left)
    (fun χ => pullGen_isGen _ _ _ _ (g.isGen χ) _)
    (fun χ U _ h => (FormalPoint.prod_gtφT k g.b χ h).trans (prod_pt _ χ h).symm)
    (fun y J hJ => (vv 0 y J hJ).trans ((val_corr hJ g.s_zero _).trans (val_one _)))
    (fun χ χ' y J hJ => by
      rw [vv _ y J hJ, vv _ y J hJ, vv _ y J hJ]
      exact FormalPoint.val_s_add g k hJ χ χ')
  exact ⟨g', (isPull_iff _ _ _).2 ⟨hb, fun χ y J hJ => (hv χ _ _ y J hJ).trans (vv χ y J hJ)⟩⟩
end GlobalTheory.ArcQ.NormalForm
