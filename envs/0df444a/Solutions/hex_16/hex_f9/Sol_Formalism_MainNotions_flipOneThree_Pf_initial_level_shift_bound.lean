-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.initial_level_shift_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:43.254048+00:00
-- url     : https://prove2.me/submissions/75a9073e-75a6-459f-9653-c83e6c57caca

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_flipOneThree_Pf_exponent_le_shifted_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_9a.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_count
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (X : Dat) (hS : 2 ≤ numSeg X.TT) (K : Cst) (hp : 1 ≤ X.p) (hJ : 0 ≤ X.J0 K) (A B j : X.TT → ℕ)
    (hj : ∀ s, j s ≤ X.Jn K) :
    X.t0 K A B ≤ X.t0 K (fun s => A s - j s) (fun s => B s - j s) + X.N * X.J0 K := by
  unfold Dat.t0 t0I t0G4
  have hJn : (X.Jn K : ℝ) ≤ X.J0 K := Nat.floor_le hJ
  have hterm : ∀ (jj : Fin (numSeg X.TT)) (i : Fin (segS X.TT jj)),
      min (ex B (segPos X.TT jj i) : ℝ) ((ex A (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)) ≤
        min (ex (fun s => B s - j s) (segPos X.TT jj i) : ℝ)
          ((ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)) + X.J0 K := by
    intro jj i
    have hP : (1 : ℝ) ≤ (X.p : ℝ) ^ ((segDists X.TT jj).get i) := one_le_pow₀ (by exact_mod_cast hp)
    have hP0 : (0 : ℝ) < (X.p : ℝ) ^ ((segDists X.TT jj).get i) := lt_of_lt_of_le one_pos hP
    have h1 := exponent_le_shifted_add B j (X.Jn K) hj (segPos X.TT jj i)
    have h2 := exponent_le_shifted_add A j (X.Jn K) hj (segStart X.TT jj)
    have h3 : (ex A (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) ≤
        (ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) + X.J0 K := by
      have h4 : (X.Jn K : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) ≤ X.Jn K :=
        div_le_self (Nat.cast_nonneg _) hP
      calc (ex A (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)
          ≤ ((ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) + X.Jn K) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) :=
            div_le_div_of_nonneg_right h2 hP0.le
        _ = (ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) +
            (X.Jn K : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i) := add_div _ _ _
        _ ≤ _ := by linarith
    rw [← min_add_add_right]
    exact min_le_min (by linarith) h3
  have hsum : ∑ jj : Fin (numSeg X.TT), ∑ i : Fin (segS X.TT jj),
      min (ex B (segPos X.TT jj i) : ℝ) ((ex A (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)) ≤
      (∑ jj : Fin (numSeg X.TT), ∑ i : Fin (segS X.TT jj),
        min (ex (fun s => B s - j s) (segPos X.TT jj i) : ℝ)
          ((ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i))) +
        X.N * X.J0 K := by
    have h1 : ∑ jj : Fin (numSeg X.TT), ∑ i : Fin (segS X.TT jj),
        min (ex B (segPos X.TT jj i) : ℝ) ((ex A (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)) ≤
        ∑ jj : Fin (numSeg X.TT), ∑ i : Fin (segS X.TT jj),
          (min (ex (fun s => B s - j s) (segPos X.TT jj i) : ℝ)
            ((ex (fun s => A s - j s) (segStart X.TT jj) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT jj).get i)) + X.J0 K) :=
      Finset.sum_le_sum fun jj _ => Finset.sum_le_sum fun i _ => hterm jj i
    refine le_trans h1 ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ jj : Fin (numSeg X.TT), (segS X.TT jj : ℝ) * X.J0 K ≤ X.N * X.J0 K := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hJ
      have h3 := sg_count X.TT hS
      have h4 : ∑ jj : Fin (numSeg X.TT), segS X.TT jj ≤ ∑ jj : Fin (numSeg X.TT), (segS X.TT jj + 1) :=
        Finset.sum_le_sum fun jj _ => Nat.le_succ _
      have h5 : ∑ jj : Fin (numSeg X.TT), segS X.TT jj ≤ X.TT.card := le_trans h4 h3
      unfold Dat.N
      exact_mod_cast h5
    linarith
  linarith
end Formalism.MainNotions.flipOneThree.Pf
