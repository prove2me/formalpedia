-- Prove2me | solution 1 for GlobalTheory.exists_smooth_fix_lowKSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:18:41.067837+00:00
-- url     : https://prove2.me/submissions/4c30c8df-8ab9-4d30-8870-bb55aeaec760

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KMapLowestKTypeSubspaceEqScalar
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothCompactSupportFixLowestKType
import Theorems.hex_91.hex_2e.Thm_GlobalTheory_exists_conjInvariant_bump
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_70.Thm_Formalism_REAL_kFacts
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb
import Theorems.hex_76.hex_b9.Thm_Formalism_REAL_unimodular
import Theorems.hex_d6.hex_be.Thm_GlobalTheory_KMapInto_kMap_lowKSub_scalar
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ) → ∃ α : Matrix (Fin n) (Fin n) ℂ → ℂ, SmoothOnG ε α ∧ HasCompactSupport (fun g : UJ ε => α (umat g)) ∧ ∀ s ∈ lowKSub ε lam σ, ∀ u : H, ∫ g : UJ ε, α (umat g) * ⟪u, σ (umat g) s⟫_ℂ ∂(muG ε) = ⟪u, s⟫_ℂ := by
  intro n ε lam H _ _ _ σ hσ hS
  obtain ⟨hemb, hrange⟩ := uJEmb n ε
  have hσ' := hσ
  obtain ⟨⟨hσ1, hm⟩, -, hcont⟩ := hσ'
  have hS' := hS
  obtain ⟨-, -, -, ⟨s0, hs0S, hs0, -⟩, -⟩ := hS'
  have hmem : ∀ g : UJ ε, umat g ∈ UJset ε := fun g => g.2
  have hmul : ∀ x y : UJ ε, umat (x * y) = umat x * umat y := fun _ _ => rfl
  have hone : umat (1 : UJ ε) = 1 := rfl
  have hcontσ : ∀ v : H, Continuous (fun g : UJ ε => σ (umat g) v) := fun v =>
    (hcont v).comp_continuous hemb.continuous hmem
  have hs0pos : 0 < ‖s0‖ := norm_pos_iff.mpr hs0
  let U : Set (UJ ε) := {g | ‖σ (umat g) s0 - s0‖ < ‖s0‖ / 2}
  have hU : U ∈ nhds (1 : UJ ε) := by
    have h1 : σ (umat (1 : UJ ε)) s0 = s0 := by rw [hone, hσ1]; rfl
    have hpre := ((hcontσ s0).continuousAt (x := 1)).preimage_mem_nhds
      (Metric.ball_mem_nhds (σ (umat (1 : UJ ε)) s0) (half_pos hs0pos))
    refine Filter.mem_of_superset hpre ?_
    intro g hg
    have hg' : dist (σ (umat g) s0) (σ (umat (1 : UJ ε)) s0) < ‖s0‖ / 2 := hg
    rw [h1, dist_eq_norm] at hg'
    exact hg'
  obtain ⟨a, ha_sm, ha_nn, ha1, ha_cpt, ha_supp, ha_conj⟩ := exists_conjInvariant_bump n ε U hU
  haveI : (muG ε).IsMulRightInvariant := ⟨fun g => unimodular n ε g⟩
  have hAc : Continuous (fun g : UJ ε => (a (umat g) : ℂ)) :=
    Complex.continuous_ofReal.comp (ha_sm.continuous.comp hemb.continuous)
  have hAcpt : HasCompactSupport (fun g : UJ ε => (a (umat g) : ℂ)) :=
    ha_cpt.comp_left Complex.ofReal_zero
  let F : H → UJ ε → H := fun v g => (a (umat g) : ℂ) • σ (umat g) v
  have hFi : ∀ v, Integrable (F v) (muG ε) := fun v =>
    (hAc.smul (hcontσ v)).integrable_of_hasCompactSupport hAcpt.smul_right
  let T : lowKSub ε lam σ →ₗ[ℂ] H :=
    { toFun := fun s => ∫ g, F s g ∂(muG ε)
      map_add' := fun x y => by
        simp only [F, Submodule.coe_add, map_add, smul_add]
        exact integral_add (hFi x) (hFi y)
      map_smul' := fun c x => by
        simp only [F, Submodule.coe_smul, map_smul, RingHom.id_apply]
        rw [← integral_smul]
        congr 1
        funext g
        rw [smul_comm] }
  have hK : ∀ k ∈ Kset ε, ∃ kk : UJ ε, umat kk = k := by
    intro k hk
    have hk' : k ∈ Set.range (fun g : UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ)) := hrange ▸ (kFacts n ε).1 k hk
    obtain ⟨kk, hkk⟩ := hk'
    exact ⟨kk, hkk⟩
  have hconj : ∀ (kk : UJ ε) (f : UJ ε → H),
      ∫ h, f (kk * h * kk⁻¹) ∂(muG ε) = ∫ g, f g ∂(muG ε) := by
    intro kk f
    calc ∫ h, f (kk * h * kk⁻¹) ∂(muG ε) = ∫ h, (fun x => f (kk * x)) (h * kk⁻¹) ∂(muG ε) := by
          congr 1
          funext h
          rw [mul_assoc]
      _ = ∫ h, f (kk * h) ∂(muG ε) := integral_mul_right_eq_self (fun x => f (kk * x)) kk⁻¹
      _ = ∫ g, f g ∂(muG ε) := integral_mul_left_eq_self f kk
  have hT : ∀ k ∈ Kset ε, ∀ s s' : lowKSub ε lam σ, (s' : H) = σ k s → T s' = σ k (T s) := by
    intro k hk s s' hss
    obtain ⟨kk, rfl⟩ := hK k hk
    show ∫ g, F s' g ∂(muG ε) = σ (umat kk) (∫ g, F s g ∂(muG ε))
    rw [← ContinuousLinearMap.integral_comp_comm _ (hFi s), ← hconj kk (F s')]
    congr 1
    funext h
    show (a (umat (kk * h * kk⁻¹)) : ℂ) • σ (umat (kk * h * kk⁻¹)) (s' : H) =
      σ (umat kk) ((a (umat h) : ℂ) • σ (umat h) (s : H))
    have ha : a (umat (kk * h * kk⁻¹)) = a (umat h) := by
      have e : umat (kk * h * kk⁻¹) = umat kk * (umat h * umat kk⁻¹) := by
        rw [hmul, hmul, mul_assoc]
      rw [e, ha_conj _ hk, ← hmul, ← hmul, inv_mul_cancel_right]
    have e1 := hm _ (hmem (kk * h * kk⁻¹)) _ (hmem kk)
    rw [← hmul, show kk * h * kk⁻¹ * kk = kk * h by group] at e1
    have e2 := hm _ (hmem kk) _ (hmem h)
    rw [← hmul] at e2
    have hs : σ (umat (kk * h * kk⁻¹)) (σ (umat kk) s) = σ (umat kk) (σ (umat h) s) := by
      calc σ (umat (kk * h * kk⁻¹)) (σ (umat kk) s)
          = ((σ (umat (kk * h * kk⁻¹))).comp (σ (umat kk))) s := rfl
        _ = σ (umat (kk * h)) s := by rw [← e1]
        _ = ((σ (umat kk)).comp (σ (umat h))) s := by rw [e2]
        _ = σ (umat kk) (σ (umat h) s) := rfl
    rw [ha, hss, hs, map_smul]
  obtain ⟨c, hc⟩ := KMapInto.kMap_lowKSub_scalar n ε lam H σ hσ hS T hT
  have hinner : ∀ (s : lowKSub ε lam σ) (u : H),
      ∫ g, (a (umat g) : ℂ) * ⟪u, σ (umat g) (s : H)⟫_ℂ ∂(muG ε) = ⟪u, T s⟫_ℂ := by
    intro s u
    show _ = ⟪u, ∫ g, F s g ∂(muG ε)⟫_ℂ
    rw [← integral_inner (hFi s)]
    simp only [F, inner_smul_right]
  have hc0 : c ≠ 0 := by
    intro hc0
    have h0 := hinner ⟨s0, hs0S⟩ s0
    rw [hc, hc0, zero_smul, inner_zero_right] at h0
    have hre : ∀ g ∈ U, 0 < (⟪s0, σ (umat g) s0⟫_ℂ).re := by
      intro g hg
      have hg' : ‖σ (umat g) s0 - s0‖ < ‖s0‖ / 2 := hg
      have e : ⟪s0, σ (umat g) s0⟫_ℂ = ⟪s0, s0⟫_ℂ + ⟪s0, σ (umat g) s0 - s0⟫_ℂ := by
        rw [inner_sub_right]; ring
      have h1 : (⟪s0, s0⟫_ℂ).re = ‖s0‖ ^ 2 := by
        have := inner_self_eq_norm_sq (𝕜 := ℂ) s0
        simpa using this
      have h2 : |(⟪s0, σ (umat g) s0 - s0⟫_ℂ).re| ≤ ‖s0‖ * ‖σ (umat g) s0 - s0‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      rw [e, Complex.add_re, h1]
      have h3 := neg_abs_le (⟪s0, σ (umat g) s0 - s0⟫_ℂ).re
      nlinarith [mul_lt_mul_of_pos_left hg' hs0pos, pow_pos hs0pos 2]
    let φ : UJ ε → ℝ := fun g => a (umat g) * (⟪s0, σ (umat g) s0⟫_ℂ).re
    have hφc : Continuous φ :=
      (ha_sm.continuous.comp hemb.continuous).mul
        (Complex.continuous_re.comp (continuous_const.inner (hcontσ s0)))
    have hφcpt : HasCompactSupport φ := ha_cpt.mul_right
    have hφnn : 0 ≤ φ := by
      intro g
      by_cases hg : a (umat g) = 0
      · simp [φ, hg]
      · exact mul_nonneg (ha_nn _) (hre g (ha_supp g hg)).le
    have hφ1 : φ 1 ≠ 0 := by
      show a (umat (1 : UJ ε)) * (⟪s0, σ (umat (1 : UJ ε)) s0⟫_ℂ).re ≠ 0
      rw [hone, hσ1, ContinuousLinearMap.one_apply]
      have h1 : (⟪s0, s0⟫_ℂ).re = ‖s0‖ ^ 2 := by
        have := inner_self_eq_norm_sq (𝕜 := ℂ) s0
        simpa using this
      rw [h1]
      exact mul_ne_zero ha1 (pow_pos hs0pos 2).ne'
    have hpos := hφc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := muG ε) hφcpt hφnn hφ1
    have hint : Integrable (fun g : UJ ε => (a (umat g) : ℂ) * ⟪s0, σ (umat g) s0⟫_ℂ) (muG ε) :=
      (hAc.mul (continuous_const.inner (hcontσ s0))).integrable_of_hasCompactSupport
        hAcpt.mul_right
    have hre_int := integral_re hint
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hre_int
    have h0' : (∫ g, (a (umat g) : ℂ) * ⟪s0, σ (umat g) s0⟫_ℂ ∂(muG ε)).re = 0 := by
      rw [show ((⟨s0, hs0S⟩ : lowKSub ε lam σ) : H) = s0 from rfl] at h0
      rw [h0, Complex.zero_re]
    have : ∫ g, φ g ∂(muG ε) = 0 := by rw [← h0', ← hre_int]
    linarith
  refine ⟨fun y => c⁻¹ * (a y : ℂ), ?_, ?_, ?_⟩
  · intro g₀ _
    refine ⟨Set.univ, fun y => c⁻¹ * (a y : ℂ), isOpen_univ, Set.mem_univ _, ?_,
      fun _ _ _ => rfl⟩
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha_sm)).contDiffOn
  · exact hAcpt.mul_left
  · intro s hs u
    have h : ∫ g, (a (umat g) : ℂ) * ⟪u, σ (umat g) s⟫_ℂ ∂(muG ε) = c * ⟪u, s⟫_ℂ := by
      have := hinner ⟨s, hs⟩ u
      rw [hc, inner_smul_right] at this
      exact this
    calc ∫ g, c⁻¹ * (a (umat g) : ℂ) * ⟪u, σ (umat g) s⟫_ℂ ∂(muG ε)
        = c⁻¹ * ∫ g, (a (umat g) : ℂ) * ⟪u, σ (umat g) s⟫_ℂ ∂(muG ε) := by
          rw [← integral_const_mul]
          congr 1
          funext g
          ring
      _ = ⟪u, s⟫_ℂ := by
          rw [h, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
end GlobalTheory
