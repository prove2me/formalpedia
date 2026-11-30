-- Prove2me | solution 1 for GlobalTheory.StabTube.tube_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:43:55.43013+00:00
-- url     : https://prove2.me/submissions/5bad3d10-15ba-48b5-aaea-64ba7c342356

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_StabTube_tube_identity
import Theorems.hex_c3.hex_a8.Thm_GlobalTheory_StabTube_exp_mem
import Theorems.hex_63.hex_81.Thm_GlobalTheory_StabTube_expK_mem
import Theorems.hex_7e.hex_6f.Thm_GlobalTheory_StabTube_chart_cont
import Theorems.hex_6e.hex_d1.Thm_GlobalTheory_StabTube_measurableSet_image_ball
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_StabTube_orb_eq_iff
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_35.hex_a4.Thm_PI_RhsWLim_W_DL_apply
import Theorems.hex_b2.hex_8c.Thm_PI_RhsWLim_W_continuous_opOrb
import Theorems.hex_92.hex_c5.Thm_PI_RhsWLim_W_measurableSet_expBall
import Theorems.hex_bc.hex_ee.Thm_PI_RhsWLim_W_opEMeas
import Theorems.hex_46.hex_dd.Thm_PI_RhsWLim_W_unimodW
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.RhsWLim.W.DL_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
open GlobalTheory GlobalTheory.StabTube
variable {k r : ℕ}
namespace GlobalTheory.StabTube
theorem _root_.solution {T' : ℝ} (hT : 0 < T') {νg νK : Measure (Mt k r)} (hk : 1 ≤ k) (hg : IsGaugeOn k r (UWb k r) νg)
    (hK : IsHaarOn (Kw k r) νK) {ρ : ℝ} (hi : Set.InjOn (psiE k r T') (Metric.ball 0 ρ)) :
    νK Set.univ * νg ((fun v => Matrix.of.symm (chart k r v)) '' Metric.ball 0 ρ) =
      νK (expBall (k := k) (r := r) (Kw k r) ρ) * νg (opOrb k r T' ⁻¹' opE k r T' ρ) := by
  have := hg.1.1
  have := hK.1
  have key : ∀ (g h : Mat k r) (v : TrE k × lieE (Kw k r)), g ∈ UWb k r → h ∈ Kw k r → chart k r v = g * h →
      psiE k r T' v.1 = opCo k r (g *ᵥ opBase k r T') := by
    intro g h v hg hh e
    refine (orb_eq_iff hT (exp_mem (gen_mem _)) hg).2 ?_
    have := congrArg (· *ᵥ wLast k r) e
    simpa only [chart, ← Matrix.mulVec_mulVec, (expK_mem _).2.2, hh.2.2] using this
  refine tube_identity (UWb k r) (Kw k r) νg νK hg.1.2.2.1 hK.2.2.1
    (fun p hp => unimodW k r νg hk hg p (mem_Kw.1 hp).1) hK.2.2.2
    ((continuous_opOrb T').measurable (opEMeas k r T' ρ)) (measurableSet_image_ball chart_cont ρ)
    (measurableSet_expBall k r _ ρ) ?_ ?_
  · rintro g hgG ⟨q, hq, e⟩
    have ha : NormedSpace.exp (opGen k r q) ∈ UWb k r := exp_mem (gen_mem q)
    have hu := HU.uwb_unit ha
    have e' := (orb_eq_iff hT ha hgG).1 e
    refine ⟨(NormedSpace.exp (opGen k r q))⁻¹ * Matrix.of g, mem_Kw.2 ⟨HU.uwb_mul (HU.uwb_inv ha) hgG, ?_⟩,
      fun h hh => ⟨?_, ?_⟩⟩
    · rw [← Matrix.mulVec_mulVec, ← e', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    · rintro ⟨v, hv, ev⟩
      have ev' : chart k r v = Matrix.of g * Matrix.of h := ev
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hv
      have hvq : v.1 = q := hi (mem_ball_zero_iff.2 hv.1) hq ((key _ _ v hgG hh ev').trans e.symm)
      refine ⟨v.2, mem_ball_zero_iff.2 hv.2, ?_⟩
      change NormedSpace.exp (unrealify (v.2 : EuclideanSpace ℝ _)) =
        (NormedSpace.exp (opGen k r q))⁻¹ * Matrix.of g * Matrix.of h
      rw [Matrix.mul_assoc, ← ev', chart, hvq, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    · rintro ⟨A, hA, eA⟩
      have eA' : NormedSpace.exp (unrealify (A : EuclideanSpace ℝ _)) =
        (NormedSpace.exp (opGen k r q))⁻¹ * Matrix.of g * Matrix.of h := eA
      refine ⟨(q, A), ?_, ?_⟩
      · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        exact ⟨mem_ball_zero_iff.1 hq, mem_ball_zero_iff.1 hA⟩
      · change chart k r (q, A) = Matrix.of g * Matrix.of h
        rw [chart, eA', Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  · rintro g hgG hn h hh ⟨v, hv, ev⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hv
    exact hn ⟨v.1, mem_ball_zero_iff.2 hv.1, key _ _ v hgG hh ev⟩
end GlobalTheory.StabTube
