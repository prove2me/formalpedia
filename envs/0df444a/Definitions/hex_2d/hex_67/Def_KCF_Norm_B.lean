-- Prove2me | Definitions.hex_2d.hex_67.Def_KCF_Norm_B
-- name    : KCF_Norm_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:04:45.32056+00:00
-- url     : https://prove2.me/theorems/2d673861-5d7c-4d0f-b91b-ddab192cdad9
-- title:
--   Normalization program: initialization phase
-- statement:
--   Correctness of the initialization phase of the normalization program: from the prologue's state it computes the offset table of the encoded lists and establishes the representation invariant for the initial state $(V, L)$ of the propagation process.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_9e.hex_c8.Def_KCF_Norm_A

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

theorem preS_facts (σ : ℕ → ℤ) (h : PreS (encList I) σ) :
    σ 16 = LL I ∧ σ 17 = iB I ∧ σ 18 = EE I ∧
    (∀ j, j < LL I → σ (iB I + j) = (encList I).getD j 0) ∧ ∀ a, EE I ≤ a → σ a = 0 := by
  obtain ⟨h16, h17, h18, hin, hz⟩ := h
  exact ⟨h16, h17, by rw [h18]; rfl, hin, hz⟩

theorem phase0pre_ht (W : ℕ) (hW : Bg I < 2 ^ W) :
    SHT W phase0pre (PreS (encList I))
      (fun σ => F0 I σ ∧ σ 33 = offN I 0 ∧ σ 25 = 0 ∧ ∀ a, EE I ≤ a → σ a = 0) phase0pre.cost := by
  apply SHT.of_wp (by decide) _ le_rfl
  intro σ hσ
  obtain ⟨h16, h17, h18, hin, hz⟩ := preS_facts I σ hσ
  have hn : σ (iB I) = I.n := by
    have := hin 0 (one_le_LL I); rw [Nat.add_zero, encList_getD_zero] at this; exact this
  have e17 : ((iB I : ℤ)).toNat = iB I := Int.toNat_natCast _
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hsq := sq_le_Bg I 1 (by norm_num)
  have hnn : I.n * I.n ≤ (σx I + 1) * (σx I + 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [wp, phase0pre, St.seqs, Ex.ok, Ex.eval, F0]
  simp (disch := omega) only [upd_ne, upd_eq, h16, h17, h18, e17, hn]
  have hiB : 64 ≤ iB I := by unfold iB inBase; omega
  and_intros
  all_goals first
    | exact True.intro
    | (norm_num; done)
    | (push_cast; omega)
    | (apply natAbs_lt_W _ (Bg I) hW <;> push_cast <;> nlinarith)
    | skip
  · intro j hj; simp (disch := omega) only [upd_ne]; exact hin j hj
  · simp [offN]
  · intro a ha; simp (disch := omega) only [upd_ne]; exact hz a ha


theorem F0_upd (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (h : F0 I σ) (h1 : a ≠ 16) (h2 : a ≠ 17) (h3 : a ≠ 18)
    (h4 : a ≠ 20) (h5 : a ≠ 30) (h6 : a ≠ 31) (h7 : a ≠ 32) (h8 : a < iB I ∨ EE I ≤ a) :
    F0 I (Function.update σ a z) := by
  obtain ⟨f16, f17, f18, f20, f30, f31, f32, fin⟩ := h
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> first | assumption | exact fin j hj

def Inv0 (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  F0 I σ ∧ σ 33 = offN I j ∧ σ 25 = (if ∃ v < j, szN I v = 0 then 1 else 0) ∧
  (∀ v, v < j → σ (EE I + v) = offN I v ∧ σ (EE I + I.n + I.n + v) = szN I v) ∧
  (∀ a, EE I + I.n ≤ a → a < EE I + I.n + I.n → σ a = 0) ∧
  (∀ a, EE I + I.n + I.n + I.n ≤ a → σ a = 0)

theorem initBody_ht (W : ℕ) (hW : Bg I < 2 ^ W) (j : ℕ) (hj : j < I.n) :
    SHT W initBody (fun σ => Inv0 I j σ ∧ σ 21 = j) (fun σ => Inv0 I (j + 1) σ ∧ σ 21 = j)
      initBody.cost := by
  apply SHT.of_wp (by decide) _ le_rfl
  rintro σ ⟨⟨hF, h33, h25, hdone, hzD, hzR⟩, h21⟩
  obtain ⟨f16, f17, f18, f20, f30, f31, f32, fin⟩ := hF
  have hiB : 64 ≤ iB I := by unfold iB inBase; omega
  have hEE : EE I = iB I + LL I := rfl
  have hoff : offN I j + 1 + szN I j ≤ LL I := by
    have := offN_mono I (show j + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this; omega
  have hsz : σ (iB I + offN I j) = szN I j := by
    rw [fin _ (by omega), encList_size I j hj]
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  simp only [wp, initBody, St.seqs, Ex.ok, Ex.eval, eIN]
  simp (disch := omega) only [upd_ne, upd_eq, f17, f18, f31, h21, h33, zc1, ← Nat.cast_add,
    Int.toNat_natCast, hsz]
  -- the next state, written once
  have key : ∀ f : ℤ, f = (if ∃ v < j + 1, szN I v = 0 then 1 else 0) →
      Inv0 I (j + 1) (Function.update (Function.update (Function.update (Function.update
        (Function.update σ (EE I + j) ↑(offN I j)) 34 ↑(szN I j)) (EE I + I.n + I.n + j) ↑(szN I j))
        25 f) 33 ↑(offN I j + 1 + szN I j)) := by
    intro f hf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine F0_upd I _ _ _ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by omega))
      refine F0_upd I _ _ _ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by omega))
      refine F0_upd I _ _ _ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (Or.inr (by omega))
      refine F0_upd I _ _ _ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by omega))
      exact F0_upd I _ _ _ ⟨f16, f17, f18, f20, f30, f31, f32, fin⟩ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · simp [offN_succ]
    · simp (disch := omega) only [upd_ne, upd_eq]; exact hf
    · intro v hv
      rcases Nat.lt_or_ge v j with hvj | hvj
      · simp (disch := omega) only [upd_ne]; exact hdone v hvj
      · have : v = j := by omega
        subst this
        constructor
        · simp (disch := omega) only [upd_ne, upd_eq]
        · simp (disch := omega) only [upd_ne, upd_eq]
    · intro a ha1 ha2; simp (disch := omega) only [upd_ne]; exact hzD a ha1 ha2
    · intro a ha; simp (disch := omega) only [upd_ne]; exact hzR a ha
  have hval2 : ∀ z : ℕ, z ≤ EE I + 3 * LL I → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz
    rw [Int.natAbs_natCast]
    have h1 : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
    generalize Bg I = B at hW hBg
    omega
  have hval : ∀ z : ℕ, z ≤ LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := fun z hz => hval2 z (by omega)
  refine ⟨⟨by norm_num, by norm_num, hval2 _ (by omega)⟩, by norm_num, by push_cast; omega, by norm_num,
    ⟨⟨by norm_num, by norm_num, hval2 _ (by omega)⟩, by push_cast; omega⟩,
    ⟨by norm_num, by norm_num, hval2 _ (by omega)⟩, by norm_num, by push_cast; omega, by norm_num,
    by simp, fun hle => ?_, fun hle => ?_⟩
  · have h0 : szN I j = 0 := by omega
    refine ⟨by norm_num, hval 1 (by omega), by norm_num,
      ⟨⟨by norm_num, hval 1 (by omega), hval _ (by omega)⟩, by norm_num, hval _ (by omega)⟩,
      key _ ?_, trivial⟩
    rw [if_pos ⟨j, by omega, h0⟩]; rfl
  · have h0 : szN I j ≠ 0 := by omega
    refine ⟨by norm_num, ⟨⟨by norm_num, hval 1 (by omega), hval _ (by omega)⟩, by norm_num,
      hval _ (by omega)⟩, ?_, trivial⟩
    have h := key (σ 25) ?_
    · convert h using 2
      symm; apply Function.update_eq_self_iff.mpr
      simp (disch := omega) only [upd_ne]
    · rw [h25]
      congr 1
      apply propext
      constructor
      · rintro ⟨v, hv, h⟩; exact ⟨v, by omega, h⟩
      · rintro ⟨v, hv, h⟩
        refine ⟨v, ?_, h⟩
        rcases Nat.lt_or_ge v j with h' | h'
        · exact h'
        · exfalso; have : v = j := by omega
          subst this; exact h0 h

theorem image_colN (v : ℕ) : (Finset.range (szN I v)).image (colN I v) = LN I v := by
  ext c
  simp only [Finset.mem_image, Finset.mem_range, colN, szN]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < ((LN I v).sort (· ≤ ·)).length := by simpa using hk
    rw [List.getD_eq_getElem _ _ hk']
    exact (Finset.mem_sort _).mp (List.getElem_mem hk')
  · intro hc
    have : c ∈ (LN I v).sort (· ≤ ·) := (Finset.mem_sort _).mpr hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp this
    exact ⟨k, by simpa using hk, by rw [List.getD_eq_getElem _ _ hk]⟩

theorem LN_val (v : ℕ) (hv : v < I.n) : LN I v = I.L ⟨v, hv⟩ := by simp [LN, hv]

theorem curSet_zero (σ : ℕ → ℤ) (v : ℕ)
    (hz : ∀ k, k < szN I v → σ (EE I + I.n + I.n + I.n + (offN I v + 1 + k)) = 0) :
    curSet I σ v = LN I v := by
  unfold curSet
  rw [Finset.filter_true_of_mem (fun k hk => hz k (Finset.mem_range.mp hk)), image_colN]

theorem phase0_ht (W : ℕ) (hW : Bg I < 2 ^ W) :
    SHT W phase0 (PreS (encList I)) (fun σ => Frame I noBk σ ∧ Rep I (PropState.init I.L) σ)
      (phase0pre.cost + forCost I.n 1 initBody.cost) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hiB : 64 ≤ iB I := by unfold iB inBase; omega
  have hEE : EE I = iB I + LL I := rfl
  have hN : I.n + 2 < 2 ^ W := by generalize Bg I = B at hW hBg; omega
  refine SHT.seq (phase0pre_ht I W hW) ?_
  have hl := SHT.forL (W := W) (i := 21) (hi := .v 20) (body := initBody)
    (P := fun σ => F0 I σ ∧ σ 33 = offN I 0 ∧ σ 25 = 0 ∧ ∀ a, EE I ≤ a → σ a = 0)
    I.n (Inv0 I) (by norm_num) (by simp [Ex.depth]) hN
    (fun σ ⟨hF, h33, h25, hz⟩ => by
      refine ⟨F0_upd I σ 21 0 hF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)), ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := omega) only [upd_ne]; exact h33
      · simp (disch := omega) only [upd_ne]; simp [h25]
      · intro v hv; omega
      · intro a ha1 _; simp (disch := omega) only [upd_ne]; exact hz a (by omega)
      · intro a ha; simp (disch := omega) only [upd_ne]; exact hz a (by omega))
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.1.2.2.2.1]⟩)
    (fun j σ z ⟨hF, h33, h25, hdone, hzD, hzR⟩ => by
      refine ⟨F0_upd I σ 21 z hF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)), ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := omega) only [upd_ne]; exact h33
      · simp (disch := omega) only [upd_ne]; exact h25
      · intro v hv; simp (disch := omega) only [upd_ne]; exact hdone v hv
      · intro a ha1 ha2; simp (disch := omega) only [upd_ne]; exact hzD a ha1 ha2
      · intro a ha; simp (disch := omega) only [upd_ne]; exact hzR a ha)
    (fun j hj => initBody_ht I W hW j hj)
  refine hl.mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨⟨hF, h33, h25, hdone, hzD, hzR⟩, _⟩
  refine ⟨⟨hF, fun v hv => (hdone v hv).1, fun i z h => by simp [noBk] at h⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hzD _ (by omega) (by omega)]; simp [PropState.init]
  · intro v hv _
    have hz : ∀ k, k < szN I v → σ (EE I + I.n + I.n + I.n + (offN I v + 1 + k)) = 0 :=
      fun k _ => hzR _ (by omega)
    refine ⟨?_, ?_⟩
    · simp only [PropState.init]; rw [curSet_zero I σ v hz, LN_val I v hv]
    · rw [(hdone v hv).2]; simp only [PropState.init, szN, LN_val I v hv]
  · rw [h25]
    congr 1
    apply propext
    simp only [PropState.HasEmpty, PropState.init, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, h0⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [← LN_val I v hv]; exact Finset.card_eq_zero.mp h0
    · rintro ⟨v, hv⟩
      refine ⟨v.val, v.isLt, ?_⟩
      simp only [szN, LN_val I v.val v.isLt]; rw [hv]; rfl
  · intro v hv k hk; left; exact hzR _ (by omega)
end KColoringFaster.ListBootstrap.Norm


