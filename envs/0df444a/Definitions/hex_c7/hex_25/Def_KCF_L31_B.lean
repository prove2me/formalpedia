-- Prove2me | Definitions.hex_c7.hex_25.Def_KCF_L31_B
-- name    : KCF_L31_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:00:11.806257+00:00
-- url     : https://prove2.me/theorems/c72515a1-9912-5b45-838e-a5ebf8ff4090
-- title:
--   Writing a restricted instance
-- statement:
--   A RAM routine that copies the encoding of a list instance $J$ to a fresh memory region while replacing the list of vertex $v$ by $\{c\}$; it writes the encoding of the restricted instance used as an oracle query in Lemma 3.1.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_8c.hex_91.Def_KCF_L31_A

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def RP1 : St := .wr (.add (.add (.v 61) (.c 1)) (.v 67)) (.rd (.add (.v 60) (.v 67)))
def RPC : St :=
  .wr (.add (.add (.add (.v 61) (.c 1)) (.v 65)) (.v 67)) (.rd (.add (.add (.v 60) (.v 64)) (.v 67)))
def RPV : St := .seq (.wr (.add (.add (.v 61) (.c 1)) (.v 65)) (.c 1))
  (.seq (.wr (.add (.add (.v 61) (.c 2)) (.v 65)) (.v 63)) (.asg 65 (.add (.v 65) (.c 2))))
def RPO : St := .seq (St.forL 67 (.add (.v 68) (.c 1)) RPC)
  (.asg 65 (.add (.add (.v 65) (.c 1)) (.v 68)))
def RPU : St := .seq (.asg 68 (.rd (.add (.v 60) (.v 64))))
  (.seq (St.ifEq (.v 66) (.v 62) RPV RPO) (.asg 64 (.add (.add (.v 64) (.c 1)) (.v 68))))
def REPL : St := .seq (St.forL 67 (.add (.c 1) (.mul (.v 40) (.v 40))) RP1)
  (.seq (.seq (.asg 64 (.add (.c 1) (.mul (.v 40) (.v 40))))
              (.asg 65 (.add (.c 1) (.mul (.v 40) (.v 40)))))
    (.seq (St.forL 66 (.v 40) RPU) (.wr (.v 61) (.v 65))))

section
variable (J : ListInstance) (v col src dst V W : ℕ) (σ0 : ℕ → ℤ)

structure RPre : Prop where
  h40 : σ0 40 = J.n
  h60 : σ0 60 = src
  h61 : σ0 61 = dst
  h62 : σ0 62 = v
  h63 : σ0 63 = col
  hsrc : ∀ j, j < (encList J).length → σ0 (src + j) = (encList J).getD j 0
  hs100 : 100 ≤ src
  hsd : src + (encList J).length ≤ dst
  hfresh : ∀ a, dst ≤ a → σ0 a = 0
  hcl : v < J.n → col ∈ LN J v
  hW : dst + 2 * (encList J).length + 100 < 2 ^ W

def RF (σ : ℕ → ℤ) : Prop := ∀ a, a < dst → (a < 64 ∨ 68 < a) → σ a = σ0 a

def RG (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ dst = 0 ∧ ∀ j, σ (dst + 1 + j) = if j < m then (encList (rInst J v col)).getD j 0 else 0

variable {J v col src dst V W σ0}

theorem RF_upd_hi {σ : ℕ → ℤ} (h : RF dst σ0 σ) (a : ℕ) (z : ℤ) (ha : dst ≤ a) :
    RF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem RF_upd_scr {σ : ℕ → ℤ} (h : RF dst σ0 σ) (a : ℕ) (z : ℤ) (h1 : 64 ≤ a) (h2 : a ≤ 68) :
    RF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem RG_upd_low {σ : ℕ → ℤ} {m : ℕ} (h : RG J v col dst m σ) (a : ℕ) (z : ℤ) (ha : a < dst) :
    RG J v col dst m (Function.update σ a z) := by
  obtain ⟨h0, h1⟩ := h
  exact ⟨by rw [Function.update_of_ne (by omega)]; exact h0,
    fun j => by rw [Function.update_of_ne (by omega)]; exact h1 j⟩

theorem RG_write {σ : ℕ → ℤ} {m : ℕ} (h : RG J v col dst m σ) :
    RG J v col dst (m + 1)
      (Function.update σ (dst + 1 + m) ((encList (rInst J v col)).getD m 0)) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h0, fun j => ?_⟩
  by_cases hj : j = m
  · subst hj; simp
  · rw [Function.update_of_ne (by omega), h1 j]
    split_ifs <;> first | rfl | omega

theorem RF_const (hP : RPre J v col src dst W σ0) {σ : ℕ → ℤ} (h : RF dst σ0 σ) :
    σ 40 = J.n ∧ σ 60 = src ∧ σ 61 = dst ∧ σ 62 = v ∧ σ 63 = col := by
  have hd : 100 ≤ dst := le_trans hP.hs100 (by have := hP.hsd; omega)
  exact ⟨(h 40 (by omega) (by omega)).trans hP.h40, (h 60 (by omega) (by omega)).trans hP.h60,
    (h 61 (by omega) (by omega)).trans hP.h61, (h 62 (by omega) (by omega)).trans hP.h62,
    (h 63 (by omega) (by omega)).trans hP.h63⟩

theorem RF_src (hP : RPre J v col src dst W σ0) {σ : ℕ → ℤ} (h : RF dst σ0 σ) (j : ℕ)
    (hj : j < (encList J).length) : σ (src + j) = (encList J).getD j 0 := by
  have := hP.hsd; have := hP.hs100
  rw [h (src + j) (by omega) (by omega)]; exact hP.hsrc j hj

theorem nn_le_len (J : ListInstance) : 1 + J.n * J.n ≤ (encList J).length := by
  rw [encList_length, offN]; omega

theorem offN_le_len (J : ListInstance) (u : ℕ) (hu : u ≤ J.n) : offN J u ≤ (encList J).length := by
  rw [encList_length]
  unfold offN
  have : ∑ w ∈ Finset.range u, (1 + szN J w) ≤ ∑ w ∈ Finset.range J.n, (1 + szN J w) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hu)
  omega

theorem offN_succ_le_len (J : ListInstance) (u : ℕ) (hu : u < J.n) :
    offN J u + 1 + szN J u ≤ (encList J).length := by
  rw [← offN_succ]; exact offN_le_len J (u + 1) hu

theorem len_rInst_le (hP : RPre J v col src dst W σ0) :
    (encList (rInst J v col)).length ≤ (encList J).length := length_rInst_le J v col hP.hcl

theorem rp1_ht (hP : RPre J v col src dst W σ0) (j : ℕ) (hj : j < 1 + J.n * J.n) :
    SHT W RP1 (fun σ => (RF dst σ0 σ ∧ RG J v col dst j σ) ∧ σ 67 = j)
      (fun σ => (RF dst σ0 σ ∧ RG J v col dst (j + 1) σ) ∧ σ 67 = j) RP1.cost := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hjl := nn_le_len J
  apply SHT.of_wp (by simp [RP1, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hF, hG⟩, h67⟩
  obtain ⟨c40, c60, c61, c62, c63⟩ := RF_const hP hF
  have ev : σ ((src : ℤ) + (j : ℤ)).toNat = (encList (rInst J v col)).getD j 0 := by
    rw [tn, RF_src hP hF j (by omega), encList_rInst_prefix J v col j hj]
  simp only [RP1, wp, Ex.ok, Ex.eval, c60, c61, h67]
  have ea : ((dst : ℤ) + 1 + (j : ℤ)).toNat = dst + 1 + j := by omega
  rw [ea, ev]
  refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega, ?_⟩
  refine ⟨⟨RF_upd_hi hF _ _ (by omega), RG_write hG⟩, ?_⟩
  rw [Function.update_of_ne (by omega)]; exact h67

def I2 (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  RF dst σ0 σ ∧ σ 64 = offN J u ∧ σ 65 = offN (rInst J v col) u ∧
    RG J v col dst (offN (rInst J v col) u) σ

def I3 (u j : ℕ) (σ : ℕ → ℤ) : Prop :=
  RF dst σ0 σ ∧ σ 64 = offN J u ∧ σ 65 = offN (rInst J v col) u ∧ σ 66 = u ∧
    σ 68 = szN J u ∧ RG J v col dst (offN (rInst J v col) u + j) σ

theorem offN_rInst_le (hP : RPre J v col src dst W σ0) (u : ℕ) (hu : u ≤ J.n) :
    offN (rInst J v col) u ≤ (encList J).length :=
  (offN_le_len (rInst J v col) u hu).trans (len_rInst_le hP)

theorem rpc_ht (hP : RPre J v col src dst W σ0) (u j : ℕ) (hu : u < J.n) (huv : u ≠ v)
    (hj : j < szN J u + 1) :
    SHT W RPC (fun σ => I3 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u j σ ∧ σ 67 = j)
      (fun σ => I3 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u (j + 1) σ ∧ σ 67 = j)
      RPC.cost := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hl1 := offN_succ_le_len J u hu
  have hl2 := offN_succ_le_len (rInst J v col) u hu
  rw [szN_rInst_ne J v col u huv] at hl2
  have hl3 := len_rInst_le hP
  apply SHT.of_wp (by simp [RPC, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hF, h64, h65, h66, h68, hG⟩, h67⟩
  obtain ⟨c40, c60, c61, c62, c63⟩ := RF_const hP hF
  have ev : σ ((src : ℤ) + (offN J u : ℤ) + (j : ℤ)).toNat =
      (encList (rInst J v col)).getD (offN (rInst J v col) u + j) 0 := by
    rw [show ((src : ℤ) + (offN J u : ℤ) + (j : ℤ)).toNat = src + (offN J u + j) by omega,
      RF_src hP hF _ (by omega), encList_rInst_list J v col u j hu huv (by omega)]
  simp only [RPC, wp, Ex.ok, Ex.eval, c60, c61, h64, h65, h67]
  have ea : ((dst : ℤ) + 1 + (offN (rInst J v col) u : ℤ) + (j : ℤ)).toNat =
      dst + 1 + (offN (rInst J v col) u + j) := by omega
  rw [ea, ev]
  refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega, ?_⟩
  have hd : dst ≤ dst + 1 + (offN (rInst J v col) u + j) := by omega
  refine ⟨⟨RF_upd_hi hF _ _ hd, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h64
  · rw [Function.update_of_ne (by omega)]; exact h65
  · rw [Function.update_of_ne (by omega)]; exact h66
  · rw [Function.update_of_ne (by omega)]; exact h68
  · rw [← Nat.add_assoc]; exact RG_write hG
  · rw [Function.update_of_ne (by omega)]; exact h67

def I5 (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  RF dst σ0 σ ∧ σ 64 = offN J u ∧ σ 65 = offN (rInst J v col) u ∧
    RG J v col dst (offN (rInst J v col) u) σ ∧ σ 66 = u ∧ σ 68 = szN J u

def I4 (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  RF dst σ0 σ ∧ σ 64 = offN J u ∧ σ 65 = offN (rInst J v col) (u + 1) ∧
    RG J v col dst (offN (rInst J v col) (u + 1)) σ ∧ σ 66 = u ∧ σ 68 = szN J u

theorem forCost_mono_N {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

def CRPO (L : ℕ) : ℕ := forCost L 3 RPC.cost + 6

def CRPU (L : ℕ) : ℕ := 8 + (2 + ((2 + (RPV.cost + CRPO L + 2)) + CRPO L + 2)) + 8

def Iw (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  RF dst σ0 σ ∧ σ 64 = offN J v ∧ σ 65 = offN (rInst J v col) v ∧
    RG J v col dst m σ ∧ σ 66 = v ∧ σ 68 = szN J v

theorem rpv_ht (hP : RPre J v col src dst W σ0) (hv : v < J.n) :
    SHT W RPV (fun σ => I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) v σ ∧ σ 66 = σ 62)
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) v) RPV.cost := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hl2 := offN_succ_le_len (rInst J v col) v hv
  rw [szN_rInst_eq J v col hv] at hl2
  have hl3 := len_rInst_le hP
  have e1 : SHT W (.wr (.add (.add (.v 61) (.c 1)) (.v 65)) (.c 1))
      (fun σ => I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) v σ ∧ σ 66 = σ 62)
      (Iw (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (offN (rInst J v col) v + 1)) 7 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hF, h64, h65, hG, h66, h68⟩, _⟩
    obtain ⟨c40, c60, c61, c62, c63⟩ := RF_const hP hF
    simp only [wp, Ex.ok, Ex.eval, c61, h65]
    have ea : ((dst : ℤ) + 1 + (offN (rInst J v col) v : ℤ)).toNat = dst + 1 + offN (rInst J v col) v := by
      omega
    rw [ea]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega, ?_⟩
    have ev : (1 : ℤ) = (encList (rInst J v col)).getD (offN (rInst J v col) v) 0 :=
      (encList_rInst_v0 J v col hv).symm
    rw [ev]
    have hd : dst ≤ dst + 1 + offN (rInst J v col) v := by omega
    refine ⟨RF_upd_hi hF _ _ hd, ?_, ?_, RG_write hG, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h64
    · rw [Function.update_of_ne (by omega)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact h66
    · rw [Function.update_of_ne (by omega)]; exact h68
  have e2 : SHT W (.wr (.add (.add (.v 61) (.c 2)) (.v 65)) (.v 63))
      (Iw (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (offN (rInst J v col) v + 1))
      (Iw (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (offN (rInst J v col) v + 2)) 7 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨hF, h64, h65, hG, h66, h68⟩
    obtain ⟨c40, c60, c61, c62, c63⟩ := RF_const hP hF
    simp only [wp, Ex.ok, Ex.eval, c61, h65, c63]
    have ea : ((dst : ℤ) + 2 + (offN (rInst J v col) v : ℤ)).toNat =
        dst + 1 + (offN (rInst J v col) v + 1) := by omega
    rw [ea]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega, ?_⟩
    have ev : ((col : ℕ) : ℤ) = (encList (rInst J v col)).getD (offN (rInst J v col) v + 1) 0 :=
      (encList_rInst_v1 J v col hv).symm
    rw [ev]
    have hd : dst ≤ dst + 1 + (offN (rInst J v col) v + 1) := by omega
    refine ⟨RF_upd_hi hF _ _ hd, ?_, ?_, RG_write hG, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h64
    · rw [Function.update_of_ne (by omega)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact h66
    · rw [Function.update_of_ne (by omega)]; exact h68
  have e3 : SHT W (.asg 65 (.add (.v 65) (.c 2)))
      (Iw (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (offN (rInst J v col) v + 2))
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) v) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h64, h65, hG, h66, h68⟩
    have eo : offN (rInst J v col) (v + 1) = offN (rInst J v col) v + 2 := by
      rw [offN_succ, szN_rInst_eq J v col hv]
    simp only [Ex.ok, Ex.eval, h65]
    refine ⟨by norm_num, ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, RF_upd_scr hF _ _ (by norm_num) (by norm_num),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h64
    · rw [Function.update_self, eo]; push_cast; ring
    · rw [eo]; exact RG_upd_low hG _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h66
    · rw [Function.update_of_ne (by omega)]; exact h68
  exact (SHT.seq e1 (SHT.seq e2 e3)).cost_le (by simp [RPV, St.cost, Ex.size])

theorem rpo_ht (hP : RPre J v col src dst W σ0) (u : ℕ) (hu : u < J.n) (huv : u ≠ v) :
    SHT W RPO (fun σ => I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u σ ∧ σ 66 ≠ σ 62)
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u) (CRPO (encList J).length) := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hl1 := offN_succ_le_len J u hu
  have hl2 := offN_succ_le_len (rInst J v col) u hu
  rw [szN_rInst_ne J v col u huv] at hl2
  have hl3 := len_rInst_le hP
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have s1 := SHT.forL (W := W) (i := 67) (hi := .add (.v 68) (.c 1)) (body := RPC)
    (P := fun σ => I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u σ ∧ σ 66 ≠ σ 62)
    (szN J u + 1) (fun j σ => I3 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u j σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨hF, h64, h65, hG, h66, h68⟩, _⟩ => ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h64,
      by rw [Function.update_of_ne (by norm_num)]; exact h65,
      by rw [Function.update_of_ne (by norm_num)]; exact h66,
      by rw [Function.update_of_ne (by norm_num)]; exact h68,
      RG_upd_low hG _ _ (by omega)⟩)
    (fun j σ _ ⟨_, _, _, _, h68, _⟩ => ⟨by
        simp only [Ex.ok, Ex.eval, h68]; exact ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩,
      by simp [Ex.eval, h68]⟩)
    (fun j σ z ⟨hF, h64, h65, h66, h68, hG⟩ => ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h64,
      by rw [Function.update_of_ne (by norm_num)]; exact h65,
      by rw [Function.update_of_ne (by norm_num)]; exact h66,
      by rw [Function.update_of_ne (by norm_num)]; exact h68,
      RG_upd_low hG _ _ (by omega)⟩)
    (fun j hj => rpc_ht hP u j hu huv hj)
  have s2 : SHT W (.asg 65 (.add (.add (.v 65) (.c 1)) (.v 68)))
      (fun σ => I3 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u (szN J u + 1) σ ∧
        σ 67 = (szN J u + 1 : ℕ))
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h64, h65, h66, h68, hG⟩, _⟩
    have eo : offN (rInst J v col) (u + 1) = offN (rInst J v col) u + 1 + szN J u := by
      rw [offN_succ, szN_rInst_ne J v col u huv]
    simp only [Ex.ok, Ex.eval, h65, h68]
    refine ⟨by norm_num, ⟨⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, by norm_num, by omega⟩,
      RF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h64
    · rw [Function.update_self, eo]; push_cast; ring
    · rw [eo, show offN (rInst J v col) u + 1 + szN J u = offN (rInst J v col) u + (szN J u + 1) by ring]
      exact RG_upd_low hG _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h66
    · rw [Function.update_of_ne (by omega)]; exact h68
  refine (SHT.seq s1 s2).cost_le ?_
  unfold CRPO
  have := forCost_mono_N (S := 3) (T := RPC.cost)
    (show szN J u + 1 ≤ (encList J).length by omega)
  simp only [Ex.size, Nat.reduceAdd] at this ⊢
  omega

theorem rpu_ht (hP : RPre J v col src dst W σ0) (u : ℕ) (hu : u < J.n) :
    SHT W RPU (fun σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u σ ∧ σ 66 = u)
      (fun σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (u + 1) σ ∧ σ 66 = u)
      (CRPU (encList J).length) := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hl1 := offN_succ_le_len J u hu
  have a1 : SHT W (.asg 68 (.rd (.add (.v 60) (.v 64))))
      (fun σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u σ ∧ σ 66 = u)
      (I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u) 5 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h64, h65, hG⟩, h66⟩
    obtain ⟨c40, c60, c61, c62, c63⟩ := RF_const hP hF
    have ev : σ ((src : ℤ) + (offN J u : ℤ)).toNat = szN J u := by
      rw [tn, RF_src hP hF _ (by omega)]
      exact encList_size J u hu
    simp only [Ex.ok, Ex.eval, c60, h64]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩,
      RF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, RG_upd_low hG _ _ (by omega), ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h64
    · rw [Function.update_of_ne (by omega)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact h66
    · rw [Function.update_self, ev]
  have a2 : SHT W (St.ifEq (.v 66) (.v 62) RPV RPO)
      (I5 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u)
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u)
      (1 + 1 + ((1 + 1 + (RPV.cost + CRPO (encList J).length + 2)) + CRPO (encList J).length + 2)) := by
    apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · by_cases huv : u = v
      · subst huv
        exact (rpv_ht hP hu).mono (fun σ ⟨h, e⟩ => ⟨h, e⟩) (fun _ h => h) le_rfl
      · refine fun σ hσ => False.elim ?_
        obtain ⟨⟨hF, _, _, _, h66, _⟩, e⟩ := hσ
        obtain ⟨_, _, _, c62, _⟩ := RF_const hP hF
        simp only [Ex.eval, h66, c62] at e
        exact huv (by exact_mod_cast e)
    · by_cases huv : u = v
      · refine fun σ hσ => False.elim ?_
        obtain ⟨⟨hF, _, _, _, h66, _⟩, e⟩ := hσ
        obtain ⟨_, _, _, c62, _⟩ := RF_const hP hF
        simp only [Ex.eval, h66, c62] at e
        exact e (by rw [huv])
      · exact (rpo_ht hP u hu huv).mono (fun σ ⟨h, e⟩ => ⟨h, e⟩) (fun _ h => h) le_rfl
  have a3 : SHT W (.asg 64 (.add (.add (.v 64) (.c 1)) (.v 68)))
      (I4 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u)
      (fun σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) (u + 1) σ ∧ σ 66 = u) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h64, h65, hG, h66, h68⟩
    simp only [Ex.ok, Ex.eval, h64, h68]
    refine ⟨by norm_num, ⟨⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, by norm_num, by omega⟩,
      ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, RG_upd_low hG _ _ (by omega)⟩, ?_⟩
    · rw [Function.update_self, offN_succ]; push_cast; ring
    · rw [Function.update_of_ne (by omega)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact h66
  exact (SHT.seq a1 (SHT.seq a2 a3)).cost_le (by unfold CRPU; omega)

def CREPL (n L : ℕ) : ℕ := forCost (1 + n * n) 5 RP1.cost + 12 + forCost n 1 (CRPU L) + 3

theorem repl_ht (hP : RPre J v col src dst W σ0) :
    SHT W REPL (· = σ0)
      (fun σ => RF dst σ0 σ ∧ σ dst = (encList (rInst J v col)).length ∧
        ∀ j, σ (dst + 1 + j) =
          if j < (encList (rInst J v col)).length then (encList (rInst J v col)).getD j 0 else 0)
      (CREPL J.n (encList J).length) := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hnn := nn_le_len J
  have hl3 := len_rInst_le hP
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hn2 : J.n ≤ J.n * J.n := Nat.le_mul_self _
  have s1 := SHT.forL (W := W) (i := 67) (hi := .add (.c 1) (.mul (.v 40) (.v 40))) (body := RP1)
    (P := (· = σ0)) (1 + J.n * J.n)
    (fun j σ => RF dst σ0 σ ∧ RG J v col dst j σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ e => by
      subst e
      refine ⟨RF_upd_scr (fun _ _ _ => rfl) _ _ (by norm_num) (by norm_num), ?_, fun j => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hP.hfresh _ le_rfl
      · rw [Function.update_of_ne (by omega), if_neg (by omega)]; exact hP.hfresh _ (by omega))
    (fun j σ _ ⟨hF, _⟩ => by
      obtain ⟨c40, _, _, _, _⟩ := RF_const hP hF
      have hm : ((J.n : ℤ) * J.n) = ((J.n * J.n : ℕ) : ℤ) := by push_cast; ring
      simp only [Ex.ok, Ex.eval, c40, hm]
      refine ⟨⟨by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), ⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by push_cast; ring⟩)
    (fun j σ z ⟨hF, hG⟩ => ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num), RG_upd_low hG _ _ (by omega)⟩)
    (fun j hj => rp1_ht hP j hj)
  have s2 : SHT W (.seq (.asg 64 (.add (.c 1) (.mul (.v 40) (.v 40))))
      (.asg 65 (.add (.c 1) (.mul (.v 40) (.v 40)))))
      (fun σ => (RF dst σ0 σ ∧ RG J v col dst (1 + J.n * J.n) σ) ∧ σ 67 = (1 + J.n * J.n : ℕ))
      (I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) 0) 12 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hF, hG⟩, _⟩
    obtain ⟨c40, _, _, _, _⟩ := RF_const hP hF
    have e0 : offN J 0 = 1 + J.n * J.n := by simp [offN]
    have e0' : offN (rInst J v col) 0 = 1 + J.n * J.n := by simp [offN, rInst_n]
    simp only [wp, Ex.ok, Ex.eval, c40]
    refine ⟨by norm_num, ⟨by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), ⟨by norm_num, by norm_num, by norm_cast; omega⟩, by norm_cast; omega⟩,
      by norm_num, ?_⟩
    rw [Function.update_of_ne (by norm_num)]
    simp only [Ex.eval, c40]
    refine ⟨⟨by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), ⟨by norm_num, by norm_num, by norm_cast; omega⟩, by norm_cast; omega⟩,
      RF_upd_scr (RF_upd_scr hF _ _ (by norm_num) (by norm_num)) _ _ (by norm_num) (by norm_num),
      ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), Function.update_self, e0]; push_cast; ring
    · rw [Function.update_self, e0']; push_cast; ring
    · rw [e0']; exact RG_upd_low (RG_upd_low hG _ _ (by omega)) _ _ (by omega)
  have s3 := SHT.forL (W := W) (i := 66) (hi := .v 40) (body := RPU)
    (P := I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) 0) J.n
    (fun u σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, h64, h65, hG⟩ => ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h64,
      by rw [Function.update_of_ne (by norm_num)]; exact h65, RG_upd_low hG _ _ (by omega)⟩)
    (fun j σ _ ⟨hF, _⟩ => by
      obtain ⟨c40, _, _, _, _⟩ := RF_const hP hF
      exact ⟨by simp [Ex.ok], by simp [Ex.eval, c40]⟩)
    (fun j σ z ⟨hF, h64, h65, hG⟩ => ⟨RF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h64,
      by rw [Function.update_of_ne (by norm_num)]; exact h65, RG_upd_low hG _ _ (by omega)⟩)
    (fun u hu => rpu_ht hP u hu)
  have s4 : SHT W (.wr (.v 61) (.v 65))
      (fun σ => I2 (J := J) (v := v) (col := col) (dst := dst) (σ0 := σ0) J.n σ ∧ σ 66 = J.n)
      (fun σ => RF dst σ0 σ ∧ σ dst = (encList (rInst J v col)).length ∧
        ∀ j, σ (dst + 1 + j) =
          if j < (encList (rInst J v col)).length then (encList (rInst J v col)).getD j 0 else 0) 3 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h64, h65, hG⟩, _⟩
    obtain ⟨_, _, c61, _, _⟩ := RF_const hP hF
    have el : offN (rInst J v col) J.n = (encList (rInst J v col)).length :=
      (encList_length (rInst J v col)).symm
    simp only [Ex.ok, Ex.eval, c61, h65]
    refine ⟨by norm_num, by norm_num, by omega, ?_⟩
    rw [Int.toNat_natCast, el]
    obtain ⟨_, hG1⟩ := hG
    refine ⟨RF_upd_hi hF _ _ le_rfl, by rw [Function.update_self], fun j => ?_⟩
    rw [Function.update_of_ne (by omega), hG1 j, el]
  exact (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 s4))).cost_le (by simp [CREPL, Ex.size]; omega)

end

end KColoringFaster.ListBootstrap.L31


