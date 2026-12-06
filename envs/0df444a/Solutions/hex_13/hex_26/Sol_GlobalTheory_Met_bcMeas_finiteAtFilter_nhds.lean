-- Prove2me | solution 1 for GlobalTheory.Met.bcMeas_finiteAtFilter_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:37.166219+00:00
-- url     : https://prove2.me/submissions/711f29f4-5a5c-492f-b812-39933e4c8711

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnDiagValExtTrace
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_HermFrame_continuousOn_diagVal_extTrace
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_12.hex_35.Thm_GlobalTheory_CxPts_MInfAt_mContDiffAt
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_ca.hex_1b.Thm_GlobalTheory_Met_bcDens_eq
import Theorems.hex_11.hex_97.Thm_GlobalTheory_Met_bcMeas_apply
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff ENNReal ComplexOrder
open GlobalTheory
open GlobalTheory.Met
open HermFrame
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {S : ShortComplex X.Modules} {r s : ℕ} {h : Met p σ S.X₂ (r + s)}
namespace GlobalTheory.Met
theorem _root_.solution [SecondCountableTopology (CxPts p σ)] [T2Space (CxPts p σ)]
    (hS : S.ShortExact) (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) (H : h.IsCInf)
    (c : AlgChart p σ 1) {y : CxPts p σ} (hy : y ∈ c.e.source) :
    (h.bcMeas hS h₁ h₃).FiniteAtFilter (𝓝 y) := by
  obtain ⟨a, ha⟩ := exists_adapted hS h₁ h₃ y
  set W := c.e.target ∩ c.e.symm ⁻¹' ptsIn p σ a.U with hWdef
  have hWo : IsOpen W := ChartGlue.isOpen_over c.e (isOpen_ptsIn a.U)
  have hyW : c.e y ∈ W := ChartGlue.mem_over c.e hy ha
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hyW
  set B := Metric.closedBall (c.e y) (ε / 2) with hBdef
  have hBW : B ⊆ W := (Metric.closedBall_subset_ball (by linarith)).trans hεW
  have hBt : B ⊆ c.e.target := hBW.trans inter_subset_left
  set K : ReciprocityTheory.L2DbarEstimates.V 1 → Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
    fun v => h.gram a.frame (c.e.symm v) with hKdef
  have hK : ∀ v ∈ W, MContDiffAt ∞ K v := fun v hv => by
    have hz := c.e.map_target hv.1
    have := (H.gram a.frame hv.2).mContDiffAt c hz
    rwa [c.e.right_inv hv.1] at this
  have hp : ∀ v ∈ W, (K v).PosDef := fun v hv => h.posDef_gram_frame hS a hv.2
  have hg := continuousOn_diagVal_extTrace hWo hK hp (EuclideanSpace.single 0 1)
  set T := c.e.symm '' B with hTdef
  have hTc : IsCompact T :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.e.continuousOn_symm.mono hBt)
  have hTs : T ⊆ c.e.source := by
    rintro _ ⟨v, hv, rfl⟩; exact c.e.map_target (hBt hv)
  have hTB : c.e '' T = B := by
    rw [hTdef, Set.image_image]
    exact (Set.image_congr fun v hv => c.e.right_inv (hBt hv)).trans (Set.image_id' B)
  refine ⟨T, ?_, ?_⟩
  · refine mem_of_superset ((c.e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hy, Metric.mem_ball_self (half_pos hε)⟩) fun z hz => ⟨c.e z, ?_, c.e.left_inv hz.1⟩
    exact Metric.ball_subset_closedBall hz.2
  · rw [bcMeas_apply hS h₁ h₃ c H hTc.isClosed.measurableSet hTs, hTB]
    have e : ∀ v ∈ B, ENNReal.ofReal (h.bcDens hS h₁ h₃ c (c.e.symm v)) =
        ENNReal.ofReal (2 * diagVal (extTrace K v) (EuclideanSpace.single 0 1)) := fun v hv => by
      rw [bcDens_eq hS h₁ h₃ a c H (c.e.map_target (hBt hv)) (hBW hv).2, bcForm,
        c.e.right_inv (hBt hv)]
    rw [setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet e]
    exact Integrable.lintegral_lt_top (((continuousOn_const.mul (hg.mono hBW))).integrableOn_compact
      (isCompact_closedBall _ _))
end GlobalTheory.Met
