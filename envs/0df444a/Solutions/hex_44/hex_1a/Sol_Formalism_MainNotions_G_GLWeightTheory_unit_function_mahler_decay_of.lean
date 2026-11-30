-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.unit_function_mahler_decay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:37.454128+00:00
-- url     : https://prove2.me/submissions/2e09db0c-ddbc-458e-86b8-2f05da8c86d8

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Theorems.hex_39.hex_b6.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_bounded_degree_exponents_iff
import Theorems.hex_e9.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_q_ge
import Theorems.hex_3d.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_multi
import Theorems.hex_52.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_unit_prod
import Theorems.hex_13.hex_53.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_bin_deg
import Theorems.hex_b0.hex_08.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_bin_eval
import Theorems.hex_52.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_f_dec
import Theorems.hex_39.hex_bb.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_prod_eq
import Theorems.hex_83.hex_c3.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_ratio
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
private theorem dUnit_lemma (P n : ℕ) : ∀ rho : ℕ,
    dUnit P n rho * ((P * n).factorial : ℚ) * (rho.factorial : ℚ) = ((P * n + rho).factorial : ℚ) := by
  intro rho
  unfold dUnit
  induction rho with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num)]
    simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ r,
      show P * n + (r + 1) = (P * n + r) + 1 by ring, Nat.factorial_succ (P * n + r)]
    push_cast
    rw [← ih]
    field_simp
    ring
private theorem fact_lemma_2 (P e rho : ℕ) :
    (((rho + P * e).factorial : ℕ) : ℚ) =
      (rho.factorial : ℚ) * (e.factorial : ℚ) * ((P.factorial : ℚ)) ^ e * cUnit P e * dUnit P e rho := by
  have hd := dUnit_lemma P e rho
  unfold cUnit
  have h1 : (P.factorial : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by positivity)
  have h2 : (e.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((P * e).factorial : ℚ) ≠ 0 := by positivity
  have h4 : (rho.factorial : ℚ) ≠ 0 := by positivity
  rw [add_comm rho, ← hd]
  field_simp
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : ∀ p, p.Prime → HDec p) (h2 : ∀ p, p.Prime → HMul p)
    (h3 : ∀ p, p.Prime → HUnit p) : FactorialUnitDecomposition D := by
  intro p hp _
  haveI := Fact.mk hp
  refine ⟨fun t rho e' _ => fact_lemma_2 _ _ _, fun σ _ t rho hr =>
    ⟨fun e' => ?_, fun inv c => ?_, fun inv c => ?_⟩⟩
  · refine asm_unit_prod Finset.univ
      (fun k => cUnit (p ^ (t k + 1)) (e' k) * dUnit (p ^ (t k + 1)) (e' k) (rho k)) ?_
    intro k _
    have hc := h3 p hp ⟨t k, rho k, true, false⟩ (hr k) (e' k)
    have hd := h3 p hp ⟨t k, rho k, false, false⟩ (hr k) (e' k)
    simp only [unitFn, if_true, if_false, Bool.false_eq_true, ↓reduceIte] at hc hd
    refine ⟨mul_ne_zero hc.1 hd.1, ?_⟩
    rw [padicValRat.mul hc.1 hd.1, hc.2, hd.2, add_zero]
  · have hf := fun k => asm_f_dec (h1 p hp) (h2 p hp) t rho hr inv k
    have hm := asm_multi (asm_f p t rho inv) hf c
    refine ⟨∑ j ∈ boundedDegreeExponents σ c, MvPolynomial.C (∏ k, mah (asm_f p t rho inv k) (j k)) *
      ∏ k, asm_bin σ k (j k), ?_, fun e' => ?_⟩
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => asm_bin_deg k (j k)).trans ?_
      exact mem_bounded_degree_exponents_iff.mp hj
    · rw [asm_prod_eq]
      have e : MvPolynomial.eval (fun k => (e' k : ℚ))
          (∑ j ∈ boundedDegreeExponents σ c, MvPolynomial.C (∏ k, mah (asm_f p t rho inv k) (j k)) *
            ∏ k, asm_bin σ k (j k)) =
          ∑ j ∈ boundedDegreeExponents σ c, (∏ k, mah (asm_f p t rho inv k) (j k)) *
            ∏ k, ((e' k).choose (j k) : ℚ) := by
        simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, asm_bin_eval]
      rw [e]
      exact hm e'
  · have hf := fun k => asm_f_dec (h1 p hp) (h2 p hp) t rho hr inv k
    refine ⟨boundedDegreeExponents σ c, fun j => ∏ k, mah (asm_f p t rho inv k) (j k), fun j hj =>
      ⟨mem_bounded_degree_exponents_iff.mp hj, padicGe_mono (asm_q_ge _ hf j) (by positivity)⟩, fun e' => ?_⟩
    rw [asm_ratio p hp t rho hr e', asm_prod_eq]
    exact asm_multi _ hf c e'
end Formalism.MainNotions.G.GLWeightTheory
