-- Prove2me | solution 1 for GlobalTheory.Mem.NormPrimes.normPrimes_short_interval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:21:25.533394+00:00
-- url     : https://prove2.me/submissions/8ee0edae-3b56-4895-bb14-c719b8576132

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_13.hex_77.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_GlobalBoundRefinements
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImagQuadIntegers
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_be.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBoundsStatement
import Definitions.hex_4a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimesPrincipalGeneratorStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeIdealsCountingBoundsStatement
import Definitions.hex_cd.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLower
import Theorems.hex_49.hex_e5.Thm_GlobalTheory_Mem_NormPrimes_err_le_rhoErr
import Theorems.hex_5b.hex_36.Thm_GlobalTheory_Mem_NormPrimes_exceptional_bounds
import Theorems.hex_3e.hex_f4.Thm_GlobalTheory_Mem_NormPrimes_normOne_of_generator
import Theorems.hex_67.hex_92.Thm_GlobalTheory_Mem_NormPrimes_ncard_le_two_mul_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_c5.Thm_Formalism_HermitianLattices_GL2PrimeSums_shortIntervalLowerBound
import Theorems.hex_54.hex_a1.Thm_Formalism_HermitianLattices_GlobalBoundRefinements_shortIntervalLowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_47.Thm_GlobalTheory_Mem_ImagQuad_exists_imagQuad_integers
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_a2.hex_ab.Thm_GlobalTheory_T_prime_ideals_counting_bounds
import Theorems.hex_c3.hex_38.Thm_GlobalTheory_T_ray_class_number_bounds
import Theorems.hex_e5.hex_09.Thm_GlobalTheory_T_ray_primes_principal_generator
import Theorems.hex_83.hex_1c.Thm_GlobalTheory_classNumber_le_four_mul_abs_discr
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormPrimes
open Formalism.HermitianLattices.GL2PrimeSums
namespace GlobalTheory.Mem.NormPrimes
theorem _root_.solution : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates → ∃ C₀ Cr cr c : ℝ, 0 < C₀ ∧ 0 < Cr ∧ 0 < cr ∧ 0 < c ∧ ∀ d M : ℕ, d.Prime → d % 4 = 3 → 100 ≤ d → 1 ≤ M → ∀ X h : ℝ, (4 * (d : ℝ) * (M : ℝ) ^ 2) ^ C₀ ≤ X → h ≤ 1 → Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr (4 * (d : ℝ) * (M : ℝ) ^ 2) X ≤ h / 100 → (4 * (d : ℝ) * (M : ℝ) ^ 2) ^ (7 : ℝ) ≤ h * X ^ ((1 : ℝ) / 3) → c * h * (4 * (d : ℝ) * (M : ℝ) ^ 2) ^ (-6 : ℝ) * X / Real.log X ≤ ((normPrimes d M X (X * (1 + h))).card : ℝ) := by
  rintro ⟨c₂, c₃, CA, cS, hc₂, hc₃, hCA, hcS, HT⟩
  have hcr : 0 < min c₃ (Real.sqrt (c₃ / 2)) := lt_min hc₃ (Real.sqrt_pos.2 (by positivity))
  obtain ⟨C₀, c, hC₀, hc, H⟩ := Formalism.HermitianLattices.GlobalBoundRefinements.shortIntervalLowerBound c₂ CA _ cS hc₂ hCA hcr hcS
  refine ⟨C₀, CA, _, c / 2, by linarith, hCA, hcr, by positivity, ?_⟩
  intro d M hdp hd4 hd100 hM X h hX hh1 hρ hB7
  obtain ⟨K, _, _, ω, hK, h2, hD, -, hgen, hnorm⟩ :=
    GlobalTheory.Mem.ImagQuad.exists_imagQuad_integers d hdp hd4
  set B : ℝ := 4 * (d : ℝ) * (M : ℝ) ^ 2 with hB
  set 𝔮 : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)} with h𝔮
  have hq0 : 𝔮 ≠ ⊥ := by
    rw [h𝔮, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (by omega)
  have hNq : (Ideal.absNorm 𝔮 : ℝ) = (M : ℝ) ^ 2 := by
    rw [h𝔮, Ideal.absNorm_span_natCast, RingOfIntegers.rank, h2]
    push_cast; rfl
  have hDR : |(discr K : ℝ)| = d := by
    rw [hD]; push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
  have hdR : (100 : ℝ) ≤ d := by exact_mod_cast hd100
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR
  obtain ⟨Q, β, θ, S, hQ1, hQ2, hθ, hβ, hS, hmain⟩ := HT K hK h2 𝔮 hq0
  rw [hDR] at hQ1 hQ2
  rw [hNq] at hQ2
  have hQB : Q ≤ B := hQ2
  have hQ4 : 4 ≤ Q := by linarith
  have hB4 : 4 ≤ B := by linarith
  obtain ⟨hfin, hfib, hdiv⟩ := GlobalTheory.T.prime_ideals_counting_bounds K hK h2
  obtain ⟨hG1, hG2, -⟩ := GlobalTheory.T.ray_class_number_bounds K 𝔮 hq0
  have hcl := GlobalTheory.classNumber_le_four_mul_abs_discr K h2
  rw [hDR] at hcl
  have hGB : (rayNo 𝔮 : ℝ) ≤ B := by
    have h1 : (rayNo 𝔮 : ℝ) ≤ (classNumber K : ℝ) * (Ideal.absNorm 𝔮 : ℝ) := by
      exact_mod_cast hG2
    rw [hNq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcl (by positivity))
  have hrfin : ∀ Y : ℝ, 1 ≤ Y → (rayPrimes 𝔮 Y).Finite := fun Y hY =>
    (hfin Y hY).1.subset (fun v hv => hv.2.1)
  let P₁ : ℝ → Set (HeightOneSpectrum (𝓞 K)) := fun Y =>
    {v ∈ rayPrimes 𝔮 Y | (Ideal.absNorm v.asIdeal).Prime}
  let P₂ : ℝ → Set (HeightOneSpectrum (𝓞 K)) := fun Y =>
    {v ∈ rayPrimes 𝔮 Y | ¬ (Ideal.absNorm v.asIdeal).Prime}
  have hsplit : ∀ Y : ℝ, 1 ≤ Y → (rayPrimes 𝔮 Y).ncard = (P₁ Y).ncard + (P₂ Y).ncard := by
    intro Y hY
    rw [← Set.ncard_union_eq ?_ ((hrfin Y hY).subset (fun v hv => hv.1))
      ((hrfin Y hY).subset (fun v hv => hv.1))]
    · congr 1
      ext v
      simp only [P₁, P₂, Set.mem_union, Set.mem_setOf_eq]
      tauto
    · exact Set.disjoint_left.2 (fun v hv hv' => hv'.2 hv.2)
  have hdfin : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔮}.Finite :=
    Ideal.finite_factors hq0
  have hX1 : 1 ≤ X := le_trans (Real.one_le_rpow (by linarith) (by linarith)) hX
  have key := (H B (rayNo 𝔮) β θ (fun Y => (P₁ Y).ncard) (fun Y => (P₂ Y).ncard)
    (fun Y => ({v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ Y}.ncard : ℝ)) hB4
    (by exact_mod_cast hG1) hGB (by rcases hθ with h | h <;> simp [h])
    (fun h0 => by
      obtain ⟨a, b⟩ := hβ (by omega)
      exact exceptional_bounds hcS hQ4 hQB a b)
    (fun Y hY => by
      have h1 : (P₂ Y).ncard ≤ {v : HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal : ℝ) ≤ Y ∧ ¬ (Ideal.absNorm v.asIdeal).Prime}.ncard :=
        Set.ncard_le_ncard (fun v hv => ⟨hv.1.2.1, hv.2⟩)
          ((hfin Y hY).1.subset (fun v hv => hv.1))
      have h2 : ((P₂ Y).ncard : ℝ) ≤ _ := Nat.cast_le.2 h1
      have := (hfin Y hY).2
      have := Real.sqrt_nonneg Y
      linarith)
    (fun Y => by
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have h1 : {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ Y}.ncard ≤
          {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔮}.ncard :=
        Set.ncard_le_ncard (fun v hv => hS v hv.1) hdfin
      have h2 : ({v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ Y}.ncard : ℝ) ≤ _ := Nat.cast_le.2 h1
      have h3 := hdiv 𝔮 hq0
      rw [hNq] at h3
      have h4 : Real.log (4 * (M : ℝ) ^ 2) ≤ Real.log B :=
        Real.log_le_log (by positivity) (by rw [hB]; nlinarith)
      linarith)
    (fun Y hY => by
      have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow (by linarith) hc₂.le) hY
      have h1 := hmain Y (le_trans (Real.rpow_le_rpow (by linarith) hQB hc₂.le) hY)
      rw [hsplit Y hY1] at h1
      push_cast at h1
      have hE : 0 ≤ Emain θ β Y :=
        nonneg_of_mul_nonneg_right (le_trans (abs_nonneg _) h1) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (err_le_rhoErr hCA hc₃ (by linarith) hQB hY1) hE))
    X hX).2 h hh1 hρ hB7
  have hρ0 : 0 < rhoErr CA (min c₃ (Real.sqrt (c₃ / 2))) B X := by unfold rhoErr; positivity
  have hh0 : 0 < h := by linarith
  have hX' : 1 ≤ X * (1 + h) := by nlinarith
  have hP1 : (P₁ (X * (1 + h))).Finite := (hrfin _ hX').subset (fun v hv => hv.1)
  have hP0 : (P₁ X).Finite := (hrfin _ hX1).subset (fun v hv => hv.1)
  have hcount : (P₁ (X * (1 + h)) \ P₁ X).ncard ≤ 2 * (normPrimes d M X (X * (1 + h))).card := by
    refine ncard_le_two_mul_card (hP1.subset Set.diff_subset)
      (fun v => Ideal.absNorm v.asIdeal) _ ?_ ?_
    · rintro v ⟨⟨hv, hp⟩, hn⟩
      have hlt : X < (Ideal.absNorm v.asIdeal : ℝ) := by
        by_contra hle
        exact hn ⟨⟨hv.1, not_lt.1 hle, hv.2.2⟩, hp⟩
      obtain ⟨π, hπ1, hπ2⟩ := GlobalTheory.T.ray_primes_principal_generator K 𝔮 hq0 _ v hv
      have hN := normOne_of_generator hgen hnorm hπ2
      rw [← hπ1] at hN
      unfold normPrimes
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨(Nat.floor_lt (by linarith)).2 hlt, Nat.le_floor hv.2.1⟩, hp, hN⟩
    · intro p hp
      have hpp : p.Prime := by
        unfold normPrimes at hp
        simp only [Finset.mem_filter] at hp
        exact hp.2.1
      refine le_trans (Set.ncard_le_ncard (fun v hv => hv.2) ?_) (hfib p hpp)
      refine (hfin p (by exact_mod_cast hpp.one_lt.le)).1.subset (fun v hv => ?_)
      have : Ideal.absNorm v.asIdeal = p := hv
      simp [this]
  have hle : (P₁ (X * (1 + h))).ncard ≤ (P₁ (X * (1 + h)) \ P₁ X).ncard + (P₁ X).ncard :=
    Set.ncard_le_ncard_diff_add_ncard _ _ hP0
  have hR : ((P₁ (X * (1 + h))).ncard : ℝ) ≤
      2 * ((normPrimes d M X (X * (1 + h))).card : ℝ) + (P₁ X).ncard := by
    exact_mod_cast hle.trans (Nat.add_le_add_right hcount _)
  have e : c / 2 * h * B ^ (-6 : ℝ) * X / Real.log X
      = (c * h * B ^ (-6 : ℝ) * X / Real.log X) / 2 := by ring
  rw [e]
  linarith
end GlobalTheory.Mem.NormPrimes
