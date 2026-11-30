-- Prove2me | solution 1 for GlobalTheory.TestLat.neg_log_le_lcv_of_integral_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:08.317239+00:00
-- url     : https://prove2.me/submissions/af359727-6af8-4a4f-b0ca-94ae01316b46

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_ce.hex_f3.Def_Formalism_PairingDivisors_PairingDivisorProofs_SumValuationNat
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Theorems.hex_2e.hex_0e.Thm_GlobalTheory_TestLat_vw_gramR_locBasis_ge
import Theorems.hex_3d.hex_d0.Thm_Formalism_DivisionValues_RationalHermitianForm_gramR_std
import Theorems.hex_ef.hex_1f.Thm_Formalism_DivisionValues_Rb_gramR_std
import Theorems.hex_fd.hex_55.Thm_Formalism_DivisionValues_Rb_gramStd
import Theorems.hex_64.hex_0c.Thm_Formalism_DivisionValues_Rb_metMat_posDef
import Theorems.hex_b7.hex_41.Thm_Formalism_DivisionValues_Rb_pos_real
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_33.hex_c2.Thm_Formalism_DivisionValues_covolume_via_basis
import Theorems.hex_64.hex_60.Thm_Formalism_DivisionValues_finite_sum_conjugation
import Theorems.hex_64.hex_79.Thm_Formalism_DivisionValues_gram_matrix_change
import Theorems.hex_c0.hex_50.Thm_Formalism_DivisionValues_index_change_formula
import Theorems.hex_f2.hex_e5.Thm_Formalism_DivisionValues_semilocal_basis_exists
import Theorems.hex_a3.hex_09.Thm_Formalism_DivisionValues_valuation_basic_properties
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_d0.Thm_Formalism_PairingDivisionLocalBalance_sum_valuation_nat
import Theorems.hex_6c.hex_10.Thm_P2M_Formalism_DivisionValues_prod_formula__ad6919c95c2d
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TestLat
namespace GlobalTheory.TestLat
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (d : ℕ) (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ), (∀ v, IsUnit (X v).det) → ∀ (Γ : Matrix (Fin d) (Fin d) K) (s : ℕ), 0 < s → Γ.det ≠ 0 → (∏ v : InfinitePlace K, ‖v.embedding Γ.det‖ ≤ ∏ v : InfinitePlace K, (gram X v (fun i => (Pi.single i 1 : Fin d → K))).det.re) → ∀ L : Submodule (𝓞 K) (Fin d → K), Submodule.IsLattice K L → (∀ x ∈ L, ∀ y ∈ L, (s : K) * (star x ⬝ᵥ Γ *ᵥ y) ∈ (algebraMap (𝓞 K) K).range) → -((d : ℝ) * Real.log s) ≤ lcv X L := by
  intro K _ _ _ _ d X hX Γ s hs hΓ hle L hL hint
  classical
  have hli : LinearIndependent K (fun i => (Pi.single i 1 : Fin d → K)) := by
    have : (fun i => (Pi.single i 1 : Fin d → K)) = ⇑(Pi.basisFun K (Fin d)) := by
      funext i; simp [Pi.basisFun_apply]
    rw [this]
    exact (Pi.basisFun K (Fin d)).linearIndependent
  obtain ⟨hfin, hlcv⟩ := covolume_via_basis K d X hX L hL _ hli
  obtain ⟨hGfin, hGpf⟩ := prod_formula' K _ hΓ
  obtain ⟨hsfin, hspf⟩ := Formalism.PairingDivisionLocalBalance.sum_valuation_nat K s
  obtain ⟨I, hI⟩ : ∃ I : HeightOneSpectrum (𝓞 K) → ℝ, I = fun w => lw w *
      (idx w (Submodule.span (𝓞 K) (Set.range (fun i => (Pi.single i 1 : Fin d → K)))) L : ℝ) :=
    ⟨_, rfl⟩
  rw [← hI] at hfin hlcv

  have hpos : ∀ v : InfinitePlace K,
      0 < (gram X v (fun i => (Pi.single i 1 : Fin d → K))).det.re := by
    intro v
    rw [Rb.gramStd]
    exact (Rb.pos_real (Rb.metMat_posDef X v (hX v)).det_pos).2
  have hpos' : ∀ v : InfinitePlace K, 0 < ‖v.embedding Γ.det‖ := fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr hΓ)
  have hmean : ∑ v : InfinitePlace K, Real.log ‖v.embedding Γ.det‖ ≤
      ∑ v, Real.log (gram X v (fun i => (Pi.single i 1 : Fin d → K))).det.re := by
    rw [← Real.log_prod (fun v _ => (hpos' v).ne'), ← Real.log_prod (fun v _ => (hpos v).ne')]
    exact Real.log_le_log (Finset.prod_pos fun v _ => hpos' v) hle
  have hinf : ∑ᶠ w, lw w * (vw w Γ.det : ℝ) ≤ (2 / (Module.finrank ℚ K : ℝ)) *
      ∑ v, Real.log (gram X v (fun i => (Pi.single i 1 : Fin d → K))).det.re := by
    rw [← hGpf]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)

  have hloc : ∀ w : HeightOneSpectrum (𝓞 K),
      0 ≤ (d : ℝ) * (lw w * (vw w (s : K) : ℝ)) + lw w * (vw w Γ.det : ℝ) + I w + I (conjPl w) := by
    intro w
    obtain ⟨hmul, hstar, hlw, -, -, -, -⟩ := valuation_basic_properties K w
    obtain ⟨f, hf⟩ := semilocal_basis_exists K d L hL w
    let γ : Matrix (Fin d) (Fin d) K := Matrix.of fun k i => f i k
    have hew : (fun i => ∑ k, γ k i • (Pi.single k (1 : K) : Fin d → K)) = f := by
      funext i j
      simp [γ, Finset.sum_apply, Pi.single_apply]
    have hdet : γ.det ≠ 0 := by
      have hu : IsUnit (Matrix.of f) := Matrix.linearIndependent_rows_iff_isUnit.mp hf.1
      have : γ = (Matrix.of f)ᵀ := by ext k i; rfl
      rw [this, Matrix.det_transpose]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hlb : IsLocBasis L w (fun i => ∑ k, γ k i • (Pi.single k (1 : K) : Fin d → K)) := by
      rw [hew]; exact hf
    obtain ⟨hi1, hi2⟩ := index_change_formula K d L hL _ hli w γ hlb
    have hgc : gramR Γ f = star γ.det * γ.det * Γ.det := by
      rw [← hew, ← Rb.gramR_std Γ]
      exact gram_matrix_change K d d _ _ γ
    have hG : gramR Γ f ≠ 0 := by
      rw [hgc]; exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hdet) hdet) hΓ
    have h := vw_gramR_locBasis_ge Γ s hs L hint w f hf hG
    rw [hgc, hmul _ _ (mul_ne_zero (star_ne_zero.mpr hdet) hdet) hΓ,
      hmul _ _ (star_ne_zero.mpr hdet) hdet, hstar] at h
    have h' : (0 : ℝ) ≤ (d : ℝ) * (vw w (s : K) : ℝ) +
        ((vw (conjPl w) γ.det : ℝ) + (vw w γ.det : ℝ) + (vw w Γ.det : ℝ)) := by exact_mod_cast h
    have hl0 : 0 ≤ lw w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have := mul_nonneg hl0 h'
    rw [hI]
    simp only
    rw [hi1, hi2, hlw]
    linarith
  have hinj : Function.Injective (conjPl : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K)) :=
    fun a b h => by rw [← ValuationRepresentative.conjPl_conjPl a, h, ValuationRepresentative.conjPl_conjPl b]
  have hfc : (Function.support fun w => I (conjPl w)).Finite := hfin.preimage hinj.injOn
  have hsfin' : (Function.support fun w : HeightOneSpectrum (𝓞 K) =>
      (d : ℝ) * (lw w * (vw w (s : K) : ℝ))).Finite :=
    hsfin.subset (Function.support_mul_subset_right _ _)
  have h12 := (hsfin'.union hGfin).subset (Function.support_add _ _)
  have h123 := (h12.union hfin).subset (Function.support_add _ _)
  have htot := finsum_nonneg hloc
  rw [finsum_add_distrib h123 hfc, finsum_add_distrib h12 hfin, finsum_add_distrib hsfin' hGfin,
    finite_sum_conjugation K I, ← mul_finsum' _ _ hsfin, hspf] at htot
  rw [hlcv]
  linarith
end GlobalTheory.TestLat
