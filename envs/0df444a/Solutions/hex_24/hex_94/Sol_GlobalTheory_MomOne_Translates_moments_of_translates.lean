-- Prove2me | solution 1 for GlobalTheory.MomOne.Translates.moments_of_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:22.300133+00:00
-- url     : https://prove2.me/submissions/0d0d3887-e9e1-4fa8-9cd2-69b6fbc8461b

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ae.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivCombMem
import Definitions.hex_27.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasureOfProducts
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSumProdLeOfCoord
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentiableU1
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrimeStatement
import Definitions.hex_fb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmulStatement
import Definitions.hex_05.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoordsStatement
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOneStatement
import Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasisStatement
import Definitions.hex_fc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslatesStatement
import Definitions.hex_8a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrameStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
import Theorems.hex_71.hex_b3.Thm_GlobalTheory_MomOne_Translates_primeTo_add
import Theorems.hex_e6.hex_73.Thm_GlobalTheory_MomOne_Translates_primeTo_common
import Theorems.hex_51.hex_a1.Thm_GlobalTheory_MomOne_Translates_product_measures
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_MomOne_Translates_product_algebraic
import Theorems.hex_34.hex_37.Thm_GlobalTheory_MomOne_Translates_beta_sum_left
import Theorems.hex_dd.hex_b1.Thm_GlobalTheory_MomOne_Translates_beta_smul_left
import Theorems.hex_7c.hex_98.Thm_GlobalTheory_MomOne_Translates_lamA_eq
import Theorems.hex_d4.hex_b0.Thm_GlobalTheory_MomOne_Translates_contDiff_opU
import Theorems.hex_13.hex_d7.Thm_GlobalTheory_MomOne_Translates_contDiff_opW
import Theorems.hex_bd.hex_f4.Thm_GlobalTheory_MomOne_Translates_theta_in_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ce.hex_45.Thm_GlobalTheory_HeisOps_contDiff_opU
import Theorems.hex_7f.hex_1a.Thm_GlobalTheory_HeisOps_contDiff_opW
import Theorems.hex_07.hex_d3.Thm_GlobalTheory_MomOne_FrameChange_beta_sum_left
import Theorems.hex_4c.hex_1d.Thm_GlobalTheory_MomOne_FramePair_beta_smul_left
import Theorems.hex_de.hex_27.Thm_GlobalTheory_MomOne_FramePair_beta_sum_left
import Theorems.hex_24.hex_e6.Thm_GlobalTheory_MomOne_Frame_beta_sum_left
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_MomOne_ShiftComp_Hom_comp
import Theorems.hex_b0.hex_9b.Thm_GlobalTheory_T_cmThetaOperator_invariant_of_lift_congr_one
import Theorems.hex_fd.hex_d1.Thm_GlobalTheory_T_exists_orthogonal_frame_norms_coprime_of_unimodular
import Theorems.hex_c3.hex_83.Thm_GlobalTheory_T_exists_padicInt_frame_change_etale_basis
import Theorems.hex_22.hex_f4.Thm_GlobalTheory_T_heisenbergOperators_orthogonalFrame_coords
import Theorems.hex_06.hex_c6.Thm_GlobalTheory_T_imagQuadraticMaximalOrder_arithmetic_at_split_prime
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_T_torsion_lift_pairing_in_orthogonal_frame
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open PowerSeries GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Translates
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Translates
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (lam : Qbar →+* ℂ_[q]) (δ : ℂ) (θ : ℂ → ℂ) (ι : ℂ ≃+* ℂ_[q]) (Ω : ℂ_[q]), d.Prime → d % 16 = 7 → Split d q → IsTh d θ → δ ≠ 0 → (∀ ι' : ℂ ≃+* ℂ_[q], ∃ Ω' : ℂ_[q], ‖Ω'‖ = 1 ∧ ThetaLaws ι' d (Ω' / ι' δ) θ) → (∀ z : Qbar, ι (z : ℂ) = lam z) → ‖Ω‖ = 1 → ThetaLaws ι d (Ω / ι δ) θ → ∀ (g : ℕ) (S : Setup g), S.d = d → S.Ok → ∀ (r : ℕ) (b : Fin r → Fin g → ℂ), S.NNBasis q b → ∀ e : (Fin g → ℂ) → ℂ, S.IsTheta e → S.AlgJets δ e → ∃ N : ℝ, ∀ t : Fin g → ℂ, S.PrimeTo q t → ∃ μ : C(Fin r → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q], ‖μ‖ = N ∧ MomentProperty lam Ω δ S b (fun _ : Fin 1 => t) μ (opU S.Hm t e) := by
  intro d q _ lam δ θ ι Ω hp h7 hS hθ hδ hL hlam hΩ hL0 g S hSd hO r b hb e he hj
  subst hSd
  have hd := hp.pos
  have hq : q.Prime := Fact.out
  obtain ⟨-, K2, -, -, -, -, K7⟩ := GlobalTheory.T.imagQuadraticMaximalOrder_arithmetic_at_split_prime S.d q ι hp h7 hS
  obtain ⟨x, a, hx, hxx, ha⟩ := GlobalTheory.T.exists_orthogonal_frame_norms_coprime_of_unimodular q g S hq hO K7
  obtain ⟨m, c, t, hc, ht, hz⟩ := theta_in_frame ι δ θ S hO hS hθ hδ hL x a hx hxx ha e he hj
  obtain ⟨C1, -, C3, C4⟩ := GlobalTheory.T.heisenbergOperators_orthogonalFrame_coords g S x a hd hxx fun i => (ha i).1
  obtain ⟨T, hT⟩ := GlobalTheory.T.exists_padicInt_frame_change_etale_basis q ι g S x a r b hO hS hx hxx ha hb
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  obtain ⟨N, hN⟩ := product_measures S.d ι δ Ω θ hd hδ hΩ0 hθ.1 hL0 a c t ht
  have hβ : ∀ u ∈ S.La, ∀ v ∈ S.La, InOK S.d (beta S.d S.Hm u v) := hO.2.2.2.2.2.2.1
  have hβ' : ∀ v, S.AlgDir v → ∀ w ∈ S.La, beta S.d S.Hm v w ∈ Qbar := by
    rintro v ⟨s, cc, u, hcc, hu, rfl⟩ w hw
    rw [beta_sum_left]
    exact sum_mem fun k _ => mul_mem (hcc k) (K2 _ (hβ _ (hu k) _ hw)).2.2
  refine ⟨N, fun t₀ ht₀ => ?_⟩
  set τ : Fin g → ℂ := fun i => beta S.d S.Hm t₀ (x i) / (a i : ℂ) with hτd
  have hτ : ∀ i, PrimeTo S.d q (τ i) := by
    obtain ⟨s, hs, hsq, hst⟩ := ht₀
    intro i
    have h1 := hβ _ hst _ (hx i)
    have h2 : (a i : ℂ) ≠ 0 := by exact_mod_cast (ha i).1.ne'
    refine ⟨s * a i, Nat.mul_pos hs (ha i).1, Nat.Coprime.mul_left hsq (ha i).2, ?_⟩
    rw [beta_smul_left] at h1
    convert h1 using 1
    simp only [hτd]; push_cast; field_simp
  obtain ⟨μ, hμ, hM⟩ := hN τ hτ
  refine ⟨μ.comp (compIso (K := ℂ_[q]) T).toLinearIsometry.toContinuousLinearMap, ?_, ?_⟩
  · rw [← hμ]; exact μ.opNorm_comp_linearIsometryEquiv (compIso T)
  intro n m' eps hI hnm hint y k ys hys f hf
  obtain ⟨s₀, hs₀, hst⟩ := primeTo_common (d := S.d) (q := q) (fun p : Fin m × Fin g => τ p.2 + t p.1 p.2)
    fun p => primeTo_add (hτ _) (ht _ _)
  have hcop : Nat.Coprime (s₀ * ∏ i, a i) (q ^ n) :=
    (Nat.Coprime.mul_left hs₀ (Nat.Coprime.prod_left fun i _ => (ha i).2)).pow_right n
  set s := (s₀ * ∏ i, a i) ^ Nat.totient (q ^ n) with hsd
  have hs1 : s ≡ 1 [MOD q ^ n] := Nat.ModEq.pow_totient hcop
  have hs2 : (s₀ * ∏ i, a i) ∣ s := dvd_pow_self _ (Nat.totient_pos.2 (pow_pos hq.pos n)).ne'
  obtain ⟨L1, L2⟩ := GlobalTheory.T.cmThetaOperator_invariant_of_lift_congr_one q lam g S r b e t₀ n m' s eps y hO hb.1 he hI hnm (hint 0) hs1
  obtain ⟨G1, G2⟩ := GlobalTheory.T.torsion_lift_pairing_in_orthogonal_frame q lam ι g S x a r b n m' s s₀ eps y hlam hO hS hx hxx ha hb.1 hI hnm hs2
  set y' : Fin g → ℂ := fun i => beta S.d S.Hm ((s : ℂ) • liftY q n eps b y) (x i) / (a i : ℂ) with hy'
  set yc : Fin k → Fin g → ℂ := fun l i => beta S.d S.Hm (ys l) (x i) / (a i : ℂ) with hyc
  have hyc' : ∀ l i, yc l i ∈ Qbar := fun l i => div_mem (hβ' _ (hys l) _ (hx i)) (natCast_mem _ _)
  have e1 : (fun l => δ⁻¹ • ys l) = fun l => ∑ i, (δ⁻¹ • yc l) i • x i := by
    funext l
    conv_lhs => rw [C1 (ys l)]
    simp only [Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, hyc]
  have e2 : (fun z : Fin g → ℂ => opW S.d S.Hm ((s : ℂ) • liftY q n eps b y) (opU S.Hm t₀ e) (∑ i, z i • x i)) =
      fun z => ∑ j, c j * ∏ i, W1 S.d (y' i) (U1 S.d (τ i) (U1 S.d (t j i) θ)) (z i) ^ a i := by
    funext z
    rw [C1 ((s : ℂ) • liftY q n eps b y), C1 t₀]
    exact (C3 m c (fun j i => U1 S.d (τ i) (U1 S.d (t j i) θ)) _
      (fun z => (C3 m c (fun j i => U1 S.d (t j i) θ) e hz τ z).1) y' z).2
  rw [← L1, e1, C4 _ (contDiff_opW _ _ _ (contDiff_opU _ _ he.1)), e2]
  have halg := product_algebraic S.d ι δ θ hp h7 hS hθ hδ hL a c hc t ht τ hτ n s₀ y' hs₀
    (fun j i => hst (j, i)) G1 k yc hyc'
  refine ⟨halg, ?_⟩
  rw [lamA_eq lam ι hlam halg]
  refine hM n s₀ y' hs₀ (fun j i => hst (j, i)) G1 k yc (compIso T f) fun A' => ?_
  obtain ⟨A, rfl⟩ := T.surjective A'
  have e3 : compIso (K := ℂ_[q]) T f (T A) = f A := by
    show f (T.symm (T A)) = f A
    rw [T.symm_apply_apply]
  have hv : vecA n b A ∈ S.La := sum_mem fun i _ => by
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hb.1 i) _
  obtain ⟨G3, G4⟩ := G2 A (T A) (hT A)
  rw [e3, hf, ← L2 _ hv, lamA_eq lam ι hlam G3, G4]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [pairD]
  congr 1
  simp only [hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lamA_eq lam ι hlam (hβ' _ (hys l) _ (hb.1 j))]
  conv_lhs => rw [C1 (ys l), beta_sum_left, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  show GlobalTheory.MomOne.zc (A j) * (ι (yc l i) * _) = _
  ring
end GlobalTheory.MomOne.Translates
