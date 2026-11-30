-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_prop_and_weyl_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:28.771515+00:00
-- url     : https://prove2.me/submissions/9d782ca3-cb22-406d-be7b-af4e83b6dbc2

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Theorems.hex_fe.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_top_bounds
import Theorems.hex_59.hex_34.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_flat
import Theorems.hex_3c.hex_f0.Thm_Formalism_MainNotions_flipOneThree_Pf_dimV_tops
import Theorems.hex_6d.hex_05.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_anti
import Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_top_shape
import Theorems.hex_00.hex_3f.Thm_Formalism_MainNotions_flipOneThree_Pf_share_abs
import Theorems.hex_9b.hex_e2.Thm_Formalism_CountingSumsFrames_hwt_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_ff.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoL_mono
import Theorems.hex_d0.hex_b5.Thm_Formalism_MainNotions_flipOneThree_Pf_dL_nonneg
import Theorems.hex_68.hex_04.Thm_Formalism_MainNotions_flipOneThree_Pf_dimHar_comm
import Theorems.hex_11.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_gaussianNumber_prime_pow_pos
import Theorems.hex_0d.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_hwt_eq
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
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
private theorem one_sub_mul_exp_le_one_of_le (x ep : ℝ) (hx : x ≤ ep) : (1 - ep) * Real.exp x ≤ 1 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos x
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le, mul_le_mul_of_nonneg_right hx h3.le]
private theorem one_add_pow_le_exp_mul (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ Real.exp (N * t) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) N
private theorem top_facts_lemma_4 {n' mm : ℕ} (TT : Finset (Fin n')) (aw bw : Fin n' → ℤ) (ccl : ℕ)
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (A B : TT → ℕ) (hB : IsBaseWeight TT aw bw ccl lam0)
    (hdom : IsDominant lam0) (hAB : ∀ s : TT, (A s : ℤ) = aw s - ccl ∧ (B s : ℤ) = bw s - ccl)
    (t0 : ℝ) (ht0 : 0 ≤ t0)
    (hPA : ∀ s : TT, ((2 * ccl : ℕ) : ℝ) ≤ t0 * A s ∧ ((2 * ccl : ℕ) : ℝ) ≤ t0 * B s) (s : TT) :
    0 < (weylDim mm (cloudAt lam0 s.val) : ℝ) ∧
    (weylDim mm (cloudAt lam0 s.val) : ℝ) * (dimHar (mm + 1) (A s) (B s) : ℝ) ≤
      (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ) ∧
    (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ) ≤
      (1 + t0) ^ (2 * mm + 1) * ((weylDim mm (cloudAt lam0 s.val) : ℝ) * (dimHar (mm + 1) (A s) (B s) : ℝ)) := by
  obtain ⟨e0, el, emid⟩ := top_shape TT aw bw ccl lam0 hB s.val s.2
  obtain ⟨hA, hB'⟩ := hAB s
  have hanti := lamAt_anti lam0 hdom s.val
  split_ifs at e0 el with he
  · have h := top_bounds mm (A s) (B s) ccl (lamAt lam0 s.val) hanti (by rw [e0]; linarith)
      (by rw [el]; linarith) emid t0 ht0 (hPA s).1 (hPA s).2
    rw [weylDim_hwt_eq] at h
    push_cast at h
    exact h
  · have h := top_bounds mm (B s) (A s) ccl (lamAt lam0 s.val) hanti (by rw [e0]; linarith)
      (by rw [el]; linarith) emid t0 ht0 (hPA s).2 (hPA s).1
    rw [weylDim_hwt_eq, dimHar_comm] at h
    push_cast at h
    exact h
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hP : CloudLowerBoundWeyl) (hW : WeylV) : CloudWeightLowerBound := by
  intro p n' R m hm TT a ccl b' aw bw lam0 A B hB hdom hz hAB hb' hbA ha hsmall t c₂ D₁ κ₁ κ₂ hD hc hc2
    hk1 hk1' hk2 h1 h2
  obtain ⟨mm, rfl⟩ : ∃ mm, m = mm + 1 := ⟨m - 1, by omega⟩
  have key := hP p n' R mm (by omega) TT a ccl aw bw lam0 A B hB hdom hz hAB ha t c₂ D₁ κ₁ κ₂ hD hc hc2
    hk1 hk1' hk2 h1 h2
  refine RhoL_mono (ht := le_rfl) (hD := le_rfl) (hX := ?_) (h := key)
  set ep : ℝ := 12 * (TT.card : ℝ) * (((mm + 1 : ℕ) : ℝ) + 1) * ccl / b' with hepdef
  set t0 : ℝ := 6 * ccl / b' with ht0def
  have ht0 : 0 ≤ t0 := by positivity
  have hep0 : 0 ≤ ep := by positivity
  have hPA : ∀ s : TT, ((2 * ccl : ℕ) : ℝ) ≤ t0 * A s ∧ ((2 * ccl : ℕ) : ℝ) ≤ t0 * B s := by
    intro s
    obtain ⟨hA3, hB3⟩ := hbA s
    have e : t0 * (b' / 3) = 2 * ccl := by
      rw [ht0def]
      field_simp
      ring
    push_cast
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hA3 ht0, mul_le_mul_of_nonneg_left hB3 ht0]
  have hF := top_facts_lemma_4 TT aw bw ccl lam0 A B hB hdom hAB t0 ht0 hPA
  have hG : ∀ s : TT, (dimHar (mm + 1) (A s + 2 * ccl) (B s + 2 * ccl) : ℝ) ≤
      (1 + t0) ^ (2 * mm + 1) * (dimHar (mm + 1) (A s) (B s) : ℝ) := fun s => by
    have h := hwt_bound mm (A s) (2 * ccl) (B s) t0 ht0 (hPA s).1 (hPA s).2
    rw [weylDim_hwt_eq, weylDim_hwt_eq] at h
    push_cast at h ⊢
    exact h
  have hN := gaussianNumber_prime_pow_pos R (mm + 1 + 1) (by omega)
  have hVL : (dimV R.Kf lam0 : ℝ) = ∏ s : TT, (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (dimV_tops hW R mm TT lam0 hdom hz)
    push_cast at this
    exact this
  have hVf : (dimV R.Kf (flatW (mm + 1) A B) : ℝ) = ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (dimV_flat hW R mm A B)
    push_cast at this
    exact this
  have hVf2 : (dimV R.Kf (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) : ℝ) =
      ∏ s : TT, (dimHar (mm + 1) (A s + 2 * ccl) (B s + 2 * ccl) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (dimV_flat hW R mm (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl))
    push_cast at this
    exact this
  have hCl : dimCl TT lam0 = ∏ s : TT, (weylDim mm (cloudAt lam0 s.val) : ℝ) := by
    unfold dimCl
    push_cast
    rfl
  set E : ℝ := (1 + t0) ^ ((2 * mm + 1) * TT.card) with hEdef
  have hc0 : ∀ s : TT, 0 ≤ (weylDim mm (cloudAt lam0 s.val) : ℝ) * (dimHar (mm + 1) (A s) (B s) : ℝ) :=
    fun s => mul_nonneg (hF s).1.le (Nat.cast_nonneg _)
  have P1 : (∏ s : TT, (weylDim mm (cloudAt lam0 s.val) : ℝ)) * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) ≤
      ∏ s : TT, (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun s _ => hc0 s) (fun s _ => (hF s).2.1)
  have P2 : ∏ s : TT, (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ) ≤
      E * ((∏ s : TT, (weylDim mm (cloudAt lam0 s.val) : ℝ)) * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ)) := by
    calc ∏ s : TT, (weylDim (mm + 2) (lamAt lam0 s.val) : ℝ)
        ≤ ∏ s : TT, ((1 + t0) ^ (2 * mm + 1) *
            ((weylDim mm (cloudAt lam0 s.val) : ℝ) * (dimHar (mm + 1) (A s) (B s) : ℝ))) :=
          Finset.prod_le_prod (fun s _ => (hc0 s).trans (hF s).2.1) (fun s _ => (hF s).2.2)
      _ = E * ((∏ s : TT, (weylDim mm (cloudAt lam0 s.val) : ℝ)) * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_coe, ← pow_mul]
  have P3 : ∏ s : TT, (dimHar (mm + 1) (A s + 2 * ccl) (B s + 2 * ccl) : ℝ) ≤
      E * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) := by
    calc ∏ s : TT, (dimHar (mm + 1) (A s + 2 * ccl) (B s + 2 * ccl) : ℝ)
        ≤ ∏ s : TT, ((1 + t0) ^ (2 * mm + 1) * (dimHar (mm + 1) (A s) (B s) : ℝ)) :=
          Finset.prod_le_prod (fun s _ => Nat.cast_nonneg _) (fun s _ => hG s)
      _ = E * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  have hx : (((2 * mm + 1) * TT.card : ℕ) : ℝ) * t0 ≤ ep := by
    rw [hepdef, ht0def]
    push_cast
    have hcd : (0 : ℝ) ≤ (TT.card : ℝ) * ccl := by positivity
    have e1 : ((2 * (mm : ℝ) + 1) * TT.card) * (6 * ccl / b') = (6 * (2 * (mm : ℝ) + 1) * (TT.card * ccl)) / b' := by
      ring
    have e2 : 12 * (TT.card : ℝ) * ((mm : ℝ) + 1 + 1) * ccl / b' = (12 * ((mm : ℝ) + 2) * (TT.card * ccl)) / b' := by
      ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by nlinarith) hb'.le
  have hEx := one_add_pow_le_exp_mul t0 ht0 ((2 * mm + 1) * TT.card)
  have hE1 : (1 - ep) * E ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hEx (by linarith)) (one_sub_mul_exp_le_one_of_le _ ep hx)
  have hE2 : E ≤ 2 := by
    have := one_sub_mul_exp_le_one_of_le _ (1 / 9) (hx.trans hsmall)
    nlinarith
  have hClnn : 0 ≤ dimCl TT lam0 := by
    rw [hCl]
    exact Finset.prod_nonneg fun s _ => (hF s).1.le
  have hVfnn : (0 : ℝ) ≤ ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) :=
    Finset.prod_nonneg fun s _ => Nat.cast_nonneg _
  have hCV : 0 ≤ (∏ s : TT, (weylDim mm (cloudAt lam0 s.val) : ℝ)) * ∏ s : TT, (dimHar (mm + 1) (A s) (B s) : ℝ) :=
    mul_nonneg (hCl ▸ hClnn) hVfnn
  have a1 : dimCl TT lam0 * dL R (flatW (mm + 1) A B) ≤ dL R lam0 := by
    unfold dL
    rw [hCl, hVL, hVf, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right P1 hN.le
  have a2 : (1 - ep) * dL R lam0 ≤ dimCl TT lam0 * dL R (flatW (mm + 1) A B) := by
    unfold dL
    rw [hCl, hVL, hVf, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have h1e : 0 ≤ 1 - ep := by linarith
    nlinarith [mul_le_mul_of_nonneg_left P2 h1e, mul_le_mul_of_nonneg_right hE1 hCV]
  have a3 : dL R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) ≤
      2 * dL R (flatW (mm + 1) A B) := by
    unfold dL
    rw [hVf2, hVf, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hN.le
    nlinarith [mul_le_mul_of_nonneg_right hE2 hVfnn]
  exact share_abs _ _ _ _ _ _ _ (dL_nonneg R lam0) (dL_nonneg R _) hClnn hk1 hk1' hk2 hep0 a1 a2 a3
end Formalism.MainNotions.flipOneThree.Pf
