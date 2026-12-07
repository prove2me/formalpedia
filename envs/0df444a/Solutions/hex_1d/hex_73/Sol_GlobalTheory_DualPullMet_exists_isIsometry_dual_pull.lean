-- Prove2me | solution 1 for GlobalTheory.DualPullMet.exists_isIsometry_dual_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:30:15.509841+00:00
-- url     : https://prove2.me/submissions/e6c6051e-25a0-4317-9599-e94c5bd0c64c

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPullbackHermitianIsometry
import Theorems.hex_1a.hex_73.Thm_GlobalTheory_DualPullMet_theta_coord
import Theorems.hex_e5.hex_0e.Thm_GlobalTheory_DualPullMet_dualMap_coord
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_66.hex_89.Thm_GlobalTheory_Met_ext_of_exists
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualPullMet
open GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
variable {X Y : Scheme.{0}}
namespace GlobalTheory.DualPullMet
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X Y : Scheme.{0}) (p : X ⟶ Sp k) (q : Y ⟶ Sp k) (f : Y ⟶ X) (hf : f ≫ p = q) (r : ℕ) (E : HermVB p r) (F : Y.Modules) (φ : (Scheme.Modules.pullback f).obj E.E ≅ F), ∃ χ : (E.dual.pull f hf).E ≅ VB.dual F, (E.dual.pull f hf).h.IsIsometry ((E.h.pull f hf).map φ).dual χ := by
  intro k _ X Y p q f hf r E F φ
  have hE := E.h.isVB
  have := hE.isQuasicoherent
  have := DualPull.isIso_theta f hE
  let χ : (Scheme.Modules.pullback f).obj (VB.dual E.E) ≅ VB.dual F :=
    asIso (DualPull.theta f E.E) ≪≫ dualIso φ.symm
  refine ⟨χ, VMetric.isIsometry_iff _ |>.2 (VMetric.ext (funext fun σ =>
    Met.ext_of_exists fun z => ?_))⟩
  have hc := hE.mem_pick (Points.PtsOver.map f hf _ z)
  set c := hE.pick (Points.PtsOver.map f hf _ z)
  have hch : ((c.pull hE f).map φ).dual = (c.dual.pull hE.dual f).map χ := by
    have H : ((c.pull hE f).map φ).dual.e = ((c.dual.pull hE.dual f).map χ).e := funext fun i =>
      ((congrArg ((dualMap φ.inv).app _) (theta_coord f c.isFrame i)).trans
        (dualMap_coord φ _ i)).symm
    exact congr(VB.Chart.mk _ $H _)
  refine ⟨((c.pull hE f).map φ).dual, hc, ?_⟩
  have e₁ : (((E.h.met σ).pull f hf).map φ).dual.G ((c.pull hE f).map φ).dual z =
      HermFrame.dualGram ((E.h.met σ).G c (Points.PtsOver.map f hf _ z)) :=
    (Met.dual_G (y := z) _ ((c.pull hE f).map φ) hc).trans (congrArg _
      ((Met.map_G (y := z) _ φ (c.pull hE f) hc).trans (Met.pull_G _ f hf c hc)))
  have e₂ : (((E.h.met σ).dual.pull f hf).map χ).G ((c.dual.pull hE.dual f).map χ) z =
      HermFrame.dualGram ((E.h.met σ).G c (Points.PtsOver.map f hf _ z)) :=
    (Met.map_G (y := z) _ χ (c.dual.pull hE.dual f) hc).trans
      ((Met.pull_G _ f hf c.dual hc).trans (Met.dual_G _ c hc))
  rw [← hch] at e₂
  exact e₁.trans e₂.symm
end GlobalTheory.DualPullMet
