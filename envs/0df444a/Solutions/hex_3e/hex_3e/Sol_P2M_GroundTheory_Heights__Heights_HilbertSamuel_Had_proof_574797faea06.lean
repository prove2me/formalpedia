-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Had_proof_574797faea06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:34:53.780984+00:00
-- url     : https://prove2.me/submissions/af716453-ac50-4a39-85bd-081933d4817b

import Mathlib
import Definitions.hex_fe.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLattice
import Definitions.hex_9f.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Assembly
import Definitions.hex_77.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PRelSlopeQuot
import Definitions.hex_cc.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SaturatedSaturation
import Theorems.hex_c5.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_bundleDegree_eq_deg_71f7951e1460
import Theorems.hex_7b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_saturation_d6d558dedd9a
import Theorems.hex_53.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_saturated_saturation_d4fe9bf51106
import Theorems.hex_97.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_saturation_2e82441fe5b9
import Theorems.hex_98.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_norm_comap_04032973c11c
import Theorems.hex_3e.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_log_le_080e5aea8b05
import Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_finrank_eq
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_7f.hex_ec.Thm_GroundTheory_Global_SUnit_finrank_eq
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_bb.hex_89.Thm_P2M_GroundTheory_Heights__Heights_GaussNormBasic_full_3d2491273173
import Theorems.hex_90.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HeightOfPoint_full_ff492ee62d88
import Theorems.hex_8e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_finrank_eq_7a942c89c61a
import Theorems.hex_8e.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_BaseChange_full_79e50294bf6a
import Theorems.hex_f1.hex_93.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_ChainSum_deg_eq_of_linearEquiv_897173931eb1
import Theorems.hex_2c.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_ChainSum_deg_sub_comap_84fe70e9ccca
import Theorems.hex_47.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_ChainSum_full_19d8853f70b8
import Theorems.hex_25.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_DiagonalChange_full_b741f37a0e58
import Theorems.hex_29.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_ExactSequence_full_357ed6ac6721
import Theorems.hex_a4.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_HadamardMeanQuotient_full_2f1c80155c55
import Theorems.hex_ec.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_HadamardMean_full_8d65fdb82131
import Theorems.hex_84.hex_66.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_HadamardQuotient_full_24fbb2f4c115
import Theorems.hex_18.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_Hadamard_full_cd8d5f7a42f2
import Theorems.hex_e9.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_full_5beaad6bc5dd
import Theorems.hex_48.hex_88.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_NormComparison_full_9cde5b128a40
import Theorems.hex_fc.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_Sublattice_full_a76d8b6a3506
import Theorems.hex_72.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_RootsOfUnityValuation_full_f82b1111a07f
import Theorems.hex_af.hex_12.Thm_P2M_GroundTheory_Heights__Heights_SchwartzZippelPerVariable_full_7523408217e6
import Theorems.hex_fa.hex_58.Thm_P2M_GroundTheory_Heights__Heights_SphereLawUnitary_full_48483896d0a6
import Theorems.hex_10.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_gramDet_comap_641348eb9df1
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open NumberField TensorProduct ComplexAt
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace Had
theorem _root_.solution : Had.Statement := by
  refine ⟨?_, ?_⟩
  · intro K _ _ E' E A lam α F
    set f := α.toLinearMap
    have hf := α.injective
    set R := LinearMap.range f
    set P := saturation R
    have hP := saturated_saturation E R
    have hRP := le_saturation R
    set n : ℝ := (Module.finrank ℚ K : ℝ) with hn_def
    have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos

    have h1 := NormComparison.full.{0, 0} K E' (E.metric.comap f hf) A fun σ x ↦ by
      rw [norm_comap]; exact α.norm_le σ x

    have h2 : (⟨E'.carrier, E.metric.comap f hf⟩ : HermitianBundle.{0} K).deg = (E.sub R).deg :=
      ChainSum.deg_eq_of_linearEquiv _ _ (LinearEquiv.ofInjective f hf) fun σ m s ↦ by
        rw [gramDet_comap E.metric f hf σ s]
        exact (gramDet_comap E.metric R.subtype R.injective_subtype σ
          (fun i ↦ LinearEquiv.ofInjective f hf (s i))).symm

    have hrk : Module.finrank (𝓞 K) (R.comap P.subtype) =
        Module.finrank (𝓞 K) (E.sub P).carrier := by
      rw [(Submodule.comapSubtypeEquivOfLe hRP).finrank_eq]
      exact (finrank_saturation E R).symm
    have h3 := (Sublattice.full.{0, 0} K (E.sub P) (R.comap P.subtype) hrk).2
    rw [ChainSum.deg_sub_comap E hRP] at h3

    have h4 := ExactSequence.full.{0, 0} K E P hP

    have hspan : Module.finrank (𝓞 K) (Submodule.span (𝓞 K) (Set.range F.vec)) =
        Module.finrank (𝓞 K) E.carrier := by
      rw [finrank_span_eq_card F.linearIndependent, Fintype.card_fin]
    obtain ⟨s, -, h5⟩ := HadamardMeanQuotient.full.{0, 0, 0} K E P hP F.vec hspan
    have h6 := sum_log_le E lam F s

    have hq : ((Module.finrank (𝓞 K) (E.carrier ⧸ P) : ℕ) : ℝ) =
        (bundleRank E : ℝ) - bundleRank E' := by
      have e1 := P.finrank_quotient_add_finrank
      have e2 : Module.finrank (𝓞 K) P = bundleRank E' := by
        rw [finrank_saturation E R]; exact LinearMap.finrank_range_of_inj hf
      rw [e2] at e1
      rw [eq_sub_iff_add_eq]
      exact_mod_cast e1
    rw [hq] at h6
    rw [bundleDegree_eq_deg, bundleDegree_eq_deg, meanLog, meanLog]
    have h7 : -(((bundleRank E : ℝ) - bundleRank E') * ∑ σ : K →+* ℂ, Real.log (lam σ)) / n ≤
        -(∑ j, ∑ σ : K →+* ℂ, Real.log (E.normAt σ (F.vec (s j)))) / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      linarith
    have e3 : (bundleRank E' : ℝ) * ((∑ σ : K →+* ℂ, Real.log (A σ)) / n) =
        Module.finrank (𝓞 K) E'.carrier * (∑ σ : K →+* ℂ, Real.log (A σ)) / n := by ring
    have e4 : ((bundleRank E : ℝ) - bundleRank E') * ((∑ σ : K →+* ℂ, Real.log (lam σ)) / n) =
        -(-(((bundleRank E : ℝ) - bundleRank E') * ∑ σ : K →+* ℂ, Real.log (lam σ)) / n) := by ring
    rw [e3, e4]
    linarith
  · intro K _ _ E lam F
    set n : ℝ := (Module.finrank ℚ K : ℝ) with hn_def
    have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
    have h1 := HadamardMean.full.{0, 0, 0} K E F.vec F.linearIndependent (Fintype.card_fin _)
    have h2 := sum_log_le E lam F id
    rw [bundleDegree_eq_deg, meanLog]
    have h3 : -((bundleRank E : ℝ) * ∑ σ : K →+* ℂ, Real.log (lam σ)) / n ≤
        -(∑ j, ∑ σ : K →+* ℂ, Real.log (E.normAt σ (F.vec (id j)))) / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      linarith
    have e : -((bundleRank E : ℝ) * ((∑ σ : K →+* ℂ, Real.log (lam σ)) / n)) =
        -((bundleRank E : ℝ) * ∑ σ : K →+* ℂ, Real.log (lam σ)) / n := by ring
    rw [e]
    exact h3.trans h1
end Had
end GroundTheory.Heights₂.Heights.HilbertSamuel
