-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.integrable_coef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:47:02.711897+00:00
-- url     : https://prove2.me/submissions/96106da8-ee6b-4d3e-a649-e0eebf5d5597

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_d6.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_cayley_signature
import Theorems.hex_d0.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_frob_conj_ge
import Theorems.hex_2a.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_pi_isometry
import Theorems.hex_eb.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_integrand_aesm
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_0d.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_inv_mem
import Theorems.hex_7c.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_one_le_gN
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_01.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_facts
import Theorems.hex_6e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_mul
import Theorems.hex_1e.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uw_closedSubgroup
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
theorem _root_.solution (hIS : S0.IntSStatement) (hDD : DecDerivStatement)
    {k r : ℕ} (hk : 1 ≤ k) {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {h : ℝ} (hgap : GapLap ε lam h) {u : Fin k → ℝ}
    {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (T : S7.KType ε (lowK ε lam)) {μ : Fin (2 * r + k + 1) → ℤ} (hμ : S7.IsMu lam μ)
    {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)} {μW μN : Measure (Mt k r)}
    (hB : IsBData z c u π μW μN) (v₁ v₂ : T.V) (ξ : Vp) {x₀ x : Mat k r}
    (hx₀ : x₀ ∈ UH (Hpk k r)) (hx : x ∈ UH (Hpk k r)) :
    Integrable (fun p : Mt k r × Mt k r =>
      psiCoef T μ P v₁ v₂ (x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  obtain ⟨hp, hq⟩ := cayley_signature hP
  have hq0 : 1 ≤ S7.q0 ε := by
    unfold S7.q0
    rw [hp, hq]
    omega
  have hHC : S7.IsHCParam lam := by
    refine ⟨hgap.1, fun a => ⟨μ a + ((a : ℕ) : ℤ) - ((2 * r + k + 1 : ℕ) : ℤ) + 1, ?_⟩⟩
    have h1 := hμ a
    simp only [ReciprocityTheory.ChartRestriction.DS.rho] at h1
    push_cast at h1 ⊢
    linarith
  obtain ⟨C, hC⟩ := hDD _ ε lam h T μ hHC hgap.2.1 hgap.2.2 hq0 hμ [] v₁ v₂
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1
  obtain ⟨c0, hc0, hcg⟩ := frob_conj_ge hPd
  set a := h / (8 * Real.sqrt (2 * (S7.q0 ε : ℝ))) with ha
  have hq0' : ((S7.q0 ε : ℕ) : ℝ) = (r : ℝ) + 1 := by
    unfold S7.q0
    rw [hp, hq, min_eq_right (by omega)]
    push_cast
    ring
  have hsp : 0 < Real.sqrt (2 * ((r : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hb : S0.bS k r < a := by
    have h3 : 8 * Real.sqrt (2 * (min (pOf ε) (qOf ε) : ℝ)) *
        (4 * max (2 * ((2 * r + k + 1 : ℕ) : ℝ) * (min (pOf ε) (qOf ε) : ℝ))
          (2 * ((qOf ε : ℝ) - 1) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2) + 1) ≤ hNeed ε := by
      unfold hNeed
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hp, hq] at h3
    have hmin : (min ((k + r : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by
      rw [min_eq_right]
      · push_cast; ring
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
    have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
    rw [hmin, hr1] at h3
    set M := max (2 * ((2 * r + k + 1 : ℕ) : ℝ) * ((r : ℝ) + 1)) (2 * (r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2)
      with hM
    have hM1 : 2 * (r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 ≤ M := le_max_right _ _
    have h0 : 0 ≤ 2 * (r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hM2 : 2 * (r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * M + 1 := by linarith
    have hlt : 8 * Real.sqrt (2 * ((r : ℝ) + 1)) * (4 * M + 1) < h := lt_of_le_of_lt h3 hgap.2.2
    rw [ha, hq0', lt_div_iff₀ (by positivity)]
    unfold S0.bS S0.nS
    calc 2 * (r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 * (8 * Real.sqrt (2 * ((r : ℝ) + 1)))
        ≤ (4 * M + 1) * (8 * Real.sqrt (2 * ((r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ = 8 * Real.sqrt (2 * ((r : ℝ) + 1)) * (4 * M + 1) := by ring
      _ < h := hlt
  have ha0 : 0 ≤ a := by
    have : 0 ≤ S0.bS k r := by unfold S0.bS S0.nS; positivity
    linarith
  have hI := hIS k r z μW μN hz hT hW hN x₀ hx₀ x hx a hb
  have : SigmaFinite μW := hW.1
  have : SigmaFinite μN := hN.1
  have hWae : ∀ᵐ y ∂μW, Matrix.of y ∈ UWset k r z := by
    rw [ae_iff]; simpa using hW.2.2.1
  have hNae : ∀ᵐ y ∂μN, Matrix.of y ∈ Nset k r := by
    rw [ae_iff]; simpa using hN.2.2.1
  have hpae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hWae).and (Measure.quasiMeasurePreserving_snd.ae hNae)
  refine Integrable.mono' (hI.const_mul (C * c0 ^ (-a) * ‖ξ‖))
    (integrand_aesm T hμ hP ⟨hz, hT, hc, hπ, hW, hN⟩ v₁ v₂ ξ hx₀ hx) ?_
  filter_upwards [hpae] with p hp'
  have hgU : x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x) ∈ UH (Hpk k r) :=
    Transport.uh_mul (Transport.uh_facts hP hx₀).2.1
      (Transport.uh_mul (Transport.uh_mul hp'.1.1 hp'.2.1) hx)
  set g := x₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x) with hg
  have hgJ := (Transport.uh_facts hP hgU).2.2
  have hCg := hC (P * g * P⁻¹) hgJ
  have hgN : 1 ≤ Formalism.FourierDecayAlt.B.gN g := S0.Dec.one_le_gN k r g hgU
  have hfr : c0 * Formalism.FourierDecayAlt.B.gN g ≤ frob (P * g * P⁻¹) := hcg g
  have hpos : 0 < c0 * Formalism.FourierDecayAlt.B.gN g := mul_pos hc0 (by linarith)
  have hfrpos : 0 < frob (P * g * P⁻¹) := lt_of_lt_of_le hpos hfr
  have hpow : frob (P * g * P⁻¹) ^ (-a) ≤ c0 ^ (-a) * Formalism.FourierDecayAlt.B.gN g ^ (-a) := by
    rw [← Real.mul_rpow hc0.le (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos hpos hfr (by linarith)
  have hC0 : 0 ≤ C := by
    have hX : 0 < frob (P * g * P⁻¹) ^ (-a) := Real.rpow_pos_of_pos hfrpos _
    have := le_trans (norm_nonneg _) hCg
    exact (mul_nonneg_iff_of_pos_right hX).mp this
  have hcoef : ‖psiCoef T μ P v₁ v₂ g‖ ≤ C * (c0 ^ (-a) * Formalism.FourierDecayAlt.B.gN g ^ (-a)) :=
    le_trans hCg (mul_le_mul_of_nonneg_left hpow hC0)
  have hchi : ‖chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ‖ = ‖ξ‖ := by
    unfold chiInv Formalism.MainNotions.S.psiGen
    rw [norm_smul, norm_star, Complex.norm_exp_I_mul_ofReal, one_mul,
      pi_isometry hz hT hπ _ ((Transport.uw_closedSubgroup k r z).inv_mem _ hp'.1)]
  rw [norm_smul, hchi]
  calc ‖psiCoef T μ P v₁ v₂ g‖ * ‖ξ‖ ≤ C * (c0 ^ (-a) * Formalism.FourierDecayAlt.B.gN g ^ (-a)) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ = C * c0 ^ (-a) * ‖ξ‖ * Formalism.FourierDecayAlt.B.gN g ^ (-a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
