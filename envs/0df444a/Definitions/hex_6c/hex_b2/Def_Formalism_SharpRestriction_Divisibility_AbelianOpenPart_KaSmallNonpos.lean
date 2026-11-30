-- Prove2me | Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
-- name    : Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:23:13.10998+00:00
-- url     : https://prove2.me/theorems/6cb251d4-c84a-46d6-831a-b89975dfb5d6
-- title:
--   Ka Small Nonpos
-- statement:
--   Definitions and structural lemmas for Ka Small Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbelianOpenPart/KaSmallNonpos.lean

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
namespace Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
def ofGaps {p : ℕ} (g : Fin p → ℕ) (i : Fin p) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k => i ≤ k), g k
theorem ofGaps_anti {p : ℕ} (g : Fin p → ℕ) : Antitone (ofGaps g) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact le_trans hab hk
lemma sigPar_succ_add_one_le_sigPar (D : D7) (τ : D.what₂.Tau) (i : ℕ) (hi : i + 1 < D.R.k - 1 + D.R.m) :
    DV.sigPar D τ (i + 1) + 1 ≤ DV.sigPar D τ i := by
  have hk : D.R.m + 3 ≤ D.R.k := D.R.m_add_three_le_k
  unfold DV.sigPar
  by_cases h1 : i + 1 < D.R.k - 1
  · have h0 : i < D.R.k - 1 := by omega
    rw [dif_pos h1, dif_pos h0]
    have a1 : (D.hc τ).v ⟨i + 1, h1⟩ < (D.hc τ).u ⟨i + 1, by omega⟩ := (D.hc τ).u_gt_v ⟨i + 1, h1⟩
    have a2 : (D.hc τ).u ⟨i + 1, by omega⟩ < (D.hc τ).v ⟨i, h0⟩ := (D.hc τ).v_gt_u ⟨i, h0⟩
    have a3 : (D.hc τ).v ⟨i + 1, h1⟩ < (D.hc τ).v ⟨i, h0⟩ := lt_trans a1 a2
    obtain ⟨x, hx⟩ := (D.hc τ).v_int ⟨i + 1, h1⟩
    obtain ⟨y, hy⟩ := (D.hc τ).v_int ⟨i, h0⟩
    rw [hx, hy] at a3 ⊢
    have a4 : x < y := by exact_mod_cast a3
    have a5 : x + 1 ≤ y := by omega
    exact_mod_cast a5
  · rw [dif_neg h1]
    by_cases h0 : i < D.R.k - 1
    · rw [dif_pos h0]
      have hm : 0 < D.R.m := by omega
      have hb : i + 1 - (D.R.k - 1) < D.R.m := by omega
      rw [dif_pos hb]
      have e1 : (⟨i + 1 - (D.R.k - 1), hb⟩ : Fin D.R.m) = ⟨0, hm⟩ :=
        Fin.ext (by show i + 1 - (D.R.k - 1) = 0; omega)
      have e2 : (⟨i + 1, by omega⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ :=
        Fin.ext (by show i + 1 = D.R.k - 1; omega)
      have a2 : (D.hc τ).u ⟨i + 1, by omega⟩ < (D.hc τ).v ⟨i, h0⟩ := (D.hc τ).v_gt_u ⟨i, h0⟩
      have a3 : -(D.hc τ).b ⟨0, hm⟩ < (D.hc τ).u ⟨D.R.k - 1, by omega⟩ :=
        (D.hc τ).u_last_gt (by omega) hm
      rw [e2] at a2
      have key : -(D.hc τ).b ⟨0, hm⟩ < (D.hc τ).v ⟨i, h0⟩ := lt_trans a3 a2
      rw [e1]
      obtain ⟨y, hy⟩ := (D.hc τ).v_int ⟨i, h0⟩
      obtain ⟨z, hz⟩ := (D.hc τ).b_int ⟨0, hm⟩
      rw [hy, hz] at key ⊢
      have a4 : -z < y := by exact_mod_cast key
      have a5 : -z + 1 ≤ y := by omega
      exact_mod_cast a5
    · rw [dif_neg h0]
      have hb1 : i + 1 - (D.R.k - 1) < D.R.m := by omega
      have hb2 : i - (D.R.k - 1) < D.R.m := by omega
      have hl : i - (D.R.k - 1) + 1 < D.R.m := by omega
      rw [dif_pos hb1, dif_pos hb2]
      have g1 := (D.hc τ).gap_be ⟨i - (D.R.k - 1), hb2⟩
      have g2 : ((D.R.t : ℚ) + 3) / 2 ≤
          (D.hc τ).b ⟨i + 1 - (D.R.k - 1), hb1⟩ - (D.hc τ).e ⟨i - (D.R.k - 1), hb2⟩ := by
        have g3 := (D.hc τ).gap_eb ⟨i - (D.R.k - 1), hb2⟩ hl
        have e3 : (⟨i + 1 - (D.R.k - 1), hb1⟩ : Fin D.R.m) = ⟨i - (D.R.k - 1) + 1, hl⟩ :=
          Fin.ext (by show i + 1 - (D.R.k - 1) = i - (D.R.k - 1) + 1; omega)
        rw [e3]
        exact g3
      have ht : (0 : ℚ) ≤ D.R.t := Nat.cast_nonneg _
      linarith
lemma aPlusQ_succ_le_aPlusQ (D : D7) (j : ℕ) (τ : D.what₂.Tau) (i : ℕ)
    (hi : i + 1 < D.R.k - 1 + D.R.m) : DV.aPlusQ D j τ (i + 1) ≤ DV.aPlusQ D j τ i := by
  have h := sigPar_succ_add_one_le_sigPar D τ i hi
  unfold DV.aPlusQ
  push_cast
  linarith
theorem kaBig_anti (D : D7) (hK : DV.KapDef D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) :
    Antitone (D.what₂.kaBig j τ) := by
  have hk : D.R.m + 3 ≤ D.R.k := D.R.m_add_three_le_k
  have hs : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have hq : ∀ i : Fin (D.R.sigW j).1, (D.what₂.kaBig j τ i : ℚ) = DV.aPlusQ D j τ i :=
    fun i => (hK j h1 h2 τ).1 i
  have step : ∀ d a : ℕ, a + d < (D.R.sigW j).1 → DV.aPlusQ D j τ (a + d) ≤ DV.aPlusQ D j τ a := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have h3 := aPlusQ_succ_le_aPlusQ D j τ (a + d) (by omega)
      have h4 := ih a (by omega)
      rw [← add_assoc]
      linarith
  intro a b hab
  have hab' : a.1 ≤ b.1 := Fin.le_def.1 hab
  have hq' : (D.what₂.kaBig j τ b : ℚ) ≤ D.what₂.kaBig j τ a := by
    rw [hq a, hq b]
    have h5 := step (b.1 - a.1) a.1 (by have := b.2; omega)
    have e : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [e] at h5
    exact h5
  exact_mod_cast hq'
lemma aMinusQ_le_aMinusQ_succ (D : D7) (j : ℕ) (τ : D.what₂.Tau) (c : ℕ)
    (hc : j + c + 1 < D.R.m) : DV.aMinusQ D j τ c ≤ DV.aMinusQ D j τ (c + 1) := by
  have h0 : j + c < D.R.m := by omega
  have h1 : j + (c + 1) < D.R.m := by omega
  have g1 := (D.hc τ).gap_be ⟨j + c, h0⟩
  have g2 : ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨j + (c + 1), h1⟩ - (D.hc τ).e ⟨j + c, h0⟩ := by
    have g3 := (D.hc τ).gap_eb ⟨j + c, h0⟩ (by show j + c + 1 < D.R.m; omega)
    have e3 : (⟨j + (c + 1), h1⟩ : Fin D.R.m) = ⟨j + c + 1, by omega⟩ :=
      Fin.ext (by show j + (c + 1) = j + c + 1; omega)
    rw [e3]
    exact g3
  have ht : (0 : ℚ) ≤ D.R.t := Nat.cast_nonneg _
  unfold DV.aMinusQ
  rw [dif_pos h0, dif_pos h1]
  push_cast
  linarith
theorem kaSmall_anti (D : D7) (hK : DV.KapDef D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) :
    Antitone (D.what₂.kaSmall j τ) := by
  have hs : (D.R.sigW j).2 = D.R.m - j := rfl
  have hq : ∀ c : Fin (D.R.sigW j).2, (D.what₂.kaSmall j τ c : ℚ) = -DV.aMinusQ D j τ c :=
    fun c => (hK j h1 h2 τ).2 c
  have step : ∀ d a : ℕ, a + d < (D.R.sigW j).2 → DV.aMinusQ D j τ a ≤ DV.aMinusQ D j τ (a + d) := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have h3 := aMinusQ_le_aMinusQ_succ D j τ (a + d) (by omega)
      have h4 := ih a (by omega)
      rw [← add_assoc]
      linarith
  intro a b hab
  have hab' : a.1 ≤ b.1 := Fin.le_def.1 hab
  have hq' : (D.what₂.kaSmall j τ b : ℚ) ≤ D.what₂.kaSmall j τ a := by
    rw [hq a, hq b]
    have h5 := step (b.1 - a.1) a.1 (by have := b.2; omega)
    have e : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [e] at h5
    linarith
  exact_mod_cast hq'
def kaWt (D : D7) (hK : DV.KapDef D) (hn : Even D.R.nV) (j : ℕ) : WeightFamilies.Wt D j :=
  if h : 1 ≤ j ∧ j ≤ D.R.m then
    { aP := fun τ i => (D.what₂.kaBig j τ i).toNat
      aM := fun τ c => (-D.what₂.kaSmall j τ (Fin.rev c)).toNat
      aPlus_antitone := fun τ _ _ hab => Int.toNat_le_toNat (kaBig_anti D hK h.1 h.2 τ hab)
      aM_anti := fun τ _ _ hab =>
        Int.toNat_le_toNat (neg_le_neg (kaSmall_anti D hK h.1 h.2 τ (Fin.rev_le_rev.2 hab)))
      n := D.R.nV
      n_even := hn }
  else WeightAlgebra.wscalar D j D.R.nV hn
section Run
variable (D : D7) {j : ℕ}
def lGapP (ka : WeightFamilies.Wt D j) (T nW : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).1) : ℕ :=
  if i.1 + 1 < (D.R.sigW j).1 then (Int.fdiv (WeightAlgebra.gapZ (ka.aP τ) i + 2) (WeightAlgebra.Tp D j T)).toNat
  else (Int.fdiv ((ka.aP τ i : ℤ) - ((WeightFamilies.dimY D j : ℤ) + 2) * nW - 2 * D.R.r) (WeightAlgebra.Tp D j T)).toNat
def lGapM (ka : WeightFamilies.Wt D j) (T : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).2) : ℕ :=
  if i.1 + 1 < (D.R.sigW j).2 then (Int.fdiv (WeightAlgebra.gapZ (ka.aM τ) i + 2) (WeightAlgebra.Tp D j T)).toNat
  else (Int.fdiv (ka.aM τ i : ℤ) (WeightAlgebra.Tp D j T)).toNat
def lWt (ka : WeightFamilies.Wt D j) (T nW : ℕ) (hW : Even nW) : WeightFamilies.Wt D j where
  aP τ := ofGaps (lGapP D ka T nW τ)
  aM τ := ofGaps (lGapM D ka T τ)
  aPlus_antitone _ := ofGaps_anti _
  aM_anti _ := ofGaps_anti _
  n := nW
  n_even := hW
def fGapP (ka wL : WeightFamilies.Wt D j) (T : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).1) : ℕ :=
  if i.1 + 1 < (D.R.sigW j).1 then (WeightAlgebra.gapZ (ka.aP τ) i - T * WeightAlgebra.gapZ (wL.aP τ) i).toNat
  else ((ka.aP τ i : ℤ) - T * wL.aP τ i).toNat
def fGapM (ka wL : WeightFamilies.Wt D j) (T : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).2) : ℕ :=
  if i.1 + 1 < (D.R.sigW j).2 then (WeightAlgebra.gapZ (ka.aM τ) i - T * WeightAlgebra.gapZ (wL.aM τ) i).toNat
  else ((ka.aM τ i : ℤ) - T * wL.aM τ i).toNat
def fWt (ka wL : WeightFamilies.Wt D j) (T nP : ℕ) (hP : Even nP) : WeightFamilies.Wt D j where
  aP τ := ofGaps (fGapP D ka wL T τ)
  aM τ := ofGaps (fGapM D ka wL T τ)
  aPlus_antitone _ := ofGaps_anti _
  aM_anti _ := ofGaps_anti _
  n := nP
  n_even := hP
end Run
end Formalism.MainNotions.DIV.Cons


