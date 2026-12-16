-- Prove2me | solution 1 for GlobalTheory.AdForm.Rebase.exists_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:30:10.499881+00:00
-- url     : https://prove2.me/submissions/eb81bf6b-7065-47ef-b9e7-862637f09c50

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_24.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStepPointOfChartBasePoint
import Definitions.hex_1d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelCharacterRepsOnAdelicUnitaryPointsStatement
import Definitions.hex_dd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePointStatement
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Definitions.hex_16.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReadsRename
import Theorems.hex_32.hex_d3.Thm_GlobalTheory_AdForm_Rebase_exists_step
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2c.hex_51.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_step
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Rebase
variable {B : Base} {X : PreX B.toPre}
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 2000000
namespace GlobalTheory.AdForm.Rebase
theorem _root_.solution {I : TC B X} (hI : I.Ok) (hP : TC.Pins B X) {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}
    {Ch : ℕ → Type} (A : TwDat I l Z u a Ch) (hA : A.Is)
    (q : ∀ i, Ch i → Formalism.L2.Col.ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u i) (κ : ∀ i, Ch i → TC.GA B (B.R.N i))
    (hoff : ∀ i, i + 1 = B.R.m → ∀ β v, ¬ I.UnderQ a v → bc (prV (E := B.host.E) v) (κ i β) = 1)
    (hpt : ∀ i, i + 1 = B.R.m → ∀ β, TC.PtOf (A.kb i β * κ i β) (extTo I.SQ (q i β)))
    (hN : ∀ i, i + 1 = B.R.m → ∀ β, (q i β).deco.1.N = Formalism.L2.Col.stdLat B.fields.E (B.R.N i)) :
    ∃ A' : TwDat I l Z u a Ch, A'.Is ∧ A'.chr = A.chr ∧ A'.b0 = A.b0 ∧ (∀ i, i + 1 ≠ B.R.m → A'.kb i = A.kb i ∧ A'.p0 i = A.p0 i) ∧
      ∀ i, i + 1 = B.R.m → ∀ β, A'.kb i β = A.kb i β * κ i β ∧ (A'.p0 i β).1.1 = q i β ∧
        cosetIn (A'.p0 i β) = cosetIn (A.p0 i β) := by
  have H : ∀ i, ∃ bad K k kA xr p0 U chi h, StepOk A i bad K k kA xr p0 U chi h ∧ (i + 1 ≠ B.R.m → k = A.kb i ∧ p0 = A.p0 i) ∧
      (i + 1 = B.R.m → ∀ β, k β = A.kb i β * κ i β ∧ (p0 β).1.1 = q i β) := by
    intro i
    by_cases hm : i + 1 = B.R.m
    · obtain ⟨bad, K, kA, xr, p0, U, chi, h, h1, h2⟩ := exists_step hI hP A hA i hm (q i) (κ i) (hoff i hm) (hpt i hm) (hN i hm)
      exact ⟨bad, K, _, kA, xr, p0, U, chi, h, h1, fun h' => absurd hm h', fun _ β => ⟨rfl, h2 β⟩⟩
    · exact ⟨A.bad i, A.K i, A.kb i, A.kA i, A.xr i, A.p0 i, A.U i, A.chi i, A.h i,
        fun hi => ⟨hA.reads i hi, hA.kA i hi, hA.base i hi, fun c => (hA.rep i hi c).2, hA.U i hi, hA.chi i hi, hA.h i hi,
          hA.fin i hi, hA.bad_le i hi⟩, fun _ => ⟨rfl, rfl⟩, fun h' => absurd h' hm⟩
  choose bad K k kA xr p0 U chi h hS hne heq using H
  refine ⟨⟨bad, A.chOf, K, k, kA, xr, A.b0, p0, U, chi, h, A.chr, A.e⟩,
    ⟨fun i hi => (hS i hi).1, fun β => ?_, fun i hi => (hS i hi).2.1, fun i hi => (hS i hi).2.2.1,
      fun i hi c => ⟨(hA.rep i hi c).1, (hS i hi).2.2.2.1 c⟩, fun i hi => (hS i hi).2.2.2.2.1, fun i hi => (hS i hi).2.2.2.2.2.1,
      fun i hi => (hS i hi).2.2.2.2.2.2.1, hA.chr, hA.idem, fun i hi => (hS i hi).2.2.2.2.2.2.2.1,
      fun i hi => (hS i hi).2.2.2.2.2.2.2.2⟩, rfl, rfl, hne, fun i hm β => ⟨(heq i hm β).1, (heq i hm β).2, ?_⟩⟩
  · show I.TopPt l Z u a (k B.R.m β)
    rw [(hne B.R.m (by omega)).1]
    exact hA.top β
  · have hi : i ≤ B.R.m := by omega
    obtain ⟨c, rfl⟩ := (hA.reads i hi).onto β
    exact ((hS i hi).2.2.2.1 c).symm.trans (hA.rep i hi c).2
end GlobalTheory.AdForm.Rebase
