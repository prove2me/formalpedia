-- Prove2me | Definitions.hex_bb.hex_87.Def_KCF_Two_C
-- name    : KCF_Two_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:28.737496+00:00
-- url     : https://prove2.me/theorems/bb87a1ac-fa61-46c3-949e-1f7a143432b6
-- title:
--   The liveness check of the 2-list-coloring program
-- statement:
--   A RAM statement `CHK` (on the CongruencyTU RAM statement layer) that scans the representation of a propagation state $c$: it sets register $29$ to $1$ exactly when $c$ has no empty list and some vertex remains, and in that case leaves in register $21$ the largest remaining vertex. The file proves its Hoare triple with cost $10+\mathrm{forCost}(n,1,100)$, which is $O(n)$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_a4.hex_88.Def_KCF_Two_B

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

def CBODY : St := St.ifLe (eDEAD (.v 22)) (.c 0) (.seq (.asg 21 (.v 22)) (.asg 29 (.c 1)))

def CHK : St := .seq (.asg 29 (.c 0)) (St.ifLe (.v 25) (.c 0) (St.forL 22 (.v 20) CBODY))

def ChkOK (c : PropState I.n) (σ : ℕ → ℤ) : Prop :=
  (¬ Live2 I c → σ 29 = 0) ∧ ∀ h : Live2 I c, σ 29 = 1 ∧ σ 21 = (c.S.max' h.2).val

def CI (bk : ℕ → Option ℤ) (c : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I bk σ ∧ Rep I c σ ∧
  ((σ 29 = 0 ∧ ∀ w ∈ c.S, j ≤ w.val) ∨
   (σ 29 = 1 ∧ ∃ w0 ∈ c.S, w0.val < j ∧ σ 21 = w0.val ∧ ∀ w ∈ c.S, w.val < j → w.val ≤ w0.val))

theorem CI_upd22 (c : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) (z : ℤ) (h : CI I bk c j σ) :
    CI I bk c j (Function.update σ 22 z) := by
  obtain ⟨hF, hR, hc⟩ := h
  obtain ⟨hF', hR'⟩ := FR_upd I c σ 22 z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
  refine ⟨hF', hR', ?_⟩
  simp only [Function.update_of_ne (show (29 : ℕ) ≠ 22 by norm_num),
    Function.update_of_ne (show (21 : ℕ) ≠ 22 by norm_num)]
  exact hc

theorem CI_skip (c : PropState I.n) (j : ℕ) (hj : j < I.n) (σ : ℕ → ℤ) (h : CI I bk c j σ)
    (hn : (⟨j, hj⟩ : Fin I.n) ∉ c.S) : CI I bk c (j + 1) σ := by
  obtain ⟨hF, hR, hc | ⟨h29, w0, hw0, hlt, h21, hmax⟩⟩ := h
  · refine ⟨hF, hR, Or.inl ⟨hc.1, fun w hw => ?_⟩⟩
    have := hc.2 w hw
    rcases Nat.lt_or_ge j w.val with h' | h'
    · omega
    · exfalso; apply hn; have : w = ⟨j, hj⟩ := Fin.ext (show w.val = j by omega)
      rw [← this]; exact hw
  · refine ⟨hF, hR, Or.inr ⟨h29, w0, hw0, by omega, h21, fun w hw hwl => ?_⟩⟩
    rcases Nat.lt_or_ge w.val j with h' | h'
    · exact hmax w hw h'
    · exfalso; apply hn; have : w = ⟨j, hj⟩ := Fin.ext (show w.val = j by omega)
      rw [← this]; exact hw

theorem CBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (c : PropState I.n) (j : ℕ) (hj : j < I.n) :
    SHT W CBODY (fun σ => CI I bk c j σ ∧ σ 22 = j) (fun σ => CI I bk c (j + 1) σ ∧ σ 22 = j) 100 := by
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    have := lin_le_Bg I 100 (by norm_num); change 1 < 2 ^ W; generalize Bg I = B at hW this
    omega
  refine SHT.cost_le (SHT.ifLe (T := 2 + 2) (by decide) (by decide) ?_ ?_ ?_) (by decide)
  · rintro σ ⟨hS, h22⟩
    exact ⟨(eval_eDEAD22 I W hW σ j hj hS.1 h22).2, h0W⟩
  · have hmid : SHT W (.asg 21 (.v 22))
        (fun σ => (CI I bk c j σ ∧ σ 22 = j) ∧ (eDEAD (.v 22)).eval σ ≤ (Ex.c 0).eval σ)
        (fun σ => Frame I bk σ ∧ Rep I c σ ∧ σ 22 = j ∧ σ 21 = j ∧ (⟨j, hj⟩ : Fin I.n) ∈ c.S) (2) := by
      apply SHT.asg (by decide)
      rintro σ ⟨⟨hS, h22⟩, hd⟩
      obtain ⟨hF, hR, _⟩ := hS
      rw [(eval_eDEAD22 I W hW σ j hj hF h22).1] at hd
      simp only [Ex.eval] at hd
      have hmem : (⟨j, hj⟩ : Fin I.n) ∈ c.S := by
        by_contra hc; have := hR.1 j hj; rw [if_neg hc] at this; omega
      obtain ⟨hF', hR'⟩ := FR_upd I c σ 21 (σ 22) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hF hR
      refine ⟨by norm_num, by simp [Ex.ok], hF', hR', ?_, ?_, hmem⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h22
      · simp only [Ex.eval, Function.update_self]; exact h22
    refine SHT.seq hmid ?_
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR, h22, h21, hmem⟩
    obtain ⟨hF', hR'⟩ := FR_upd I c σ 29 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hF hR
    refine ⟨by norm_num, h1W, ⟨hF', hR', Or.inr ⟨?_, ⟨j, hj⟩, hmem, by simp, ?_,
      fun w _ hw => by simp at hw ⊢; omega⟩⟩, ?_⟩
    · simp [Ex.eval]
    · rw [Function.update_of_ne (by norm_num)]; exact h21
    · rw [Function.update_of_ne (by norm_num)]; exact h22
  · rintro σ ⟨hS, h22⟩ hd
    rw [(eval_eDEAD22 I W hW σ j hj hS.1 h22).1] at hd
    simp only [Ex.eval] at hd
    refine ⟨CI_skip I c j hj σ hS ?_, h22⟩
    intro hm; have := hS.2.1.1 j hj; rw [if_pos hm] at this; omega

noncomputable def CKc : ℕ := 10 + forCost I.n 1 100

theorem CHK_ht (W : ℕ) (hW : Bg I < 2 ^ W) (c : PropState I.n) :
    SHT W CHK (fun σ => Frame I bk σ ∧ Rep I c σ) (fun σ => Frame I bk σ ∧ Rep I c σ ∧ ChkOK I c σ)
      (CKc I) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have hn2 : I.n + 2 < 2 ^ W := by
    have := n_le_LL I; have := LL_le_σ I; generalize Bg I = B at hW hBg; omega
  have a1 : SHT W (.asg 29 (.c 0)) (fun σ => Frame I bk σ ∧ Rep I c σ)
      (fun σ => Frame I bk σ ∧ Rep I c σ ∧ σ 29 = 0) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR⟩
    obtain ⟨hF', hR'⟩ := FR_upd I c σ 29 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hF hR
    exact ⟨by norm_num, h0W, hF', hR', by simp [Ex.eval]⟩
  have a2 := SHT.forL (W := W) (i := 22) (hi := .v 20) (body := CBODY)
    (P := fun σ => (Frame I bk σ ∧ Rep I c σ ∧ σ 29 = 0) ∧ (Ex.v 25).eval σ ≤ (Ex.c 0).eval σ)
    I.n (CI I bk c) (by norm_num) (by decide) hn2
    (fun σ ⟨⟨hF, hR, h29⟩, _⟩ => CI_upd22 I c 0 σ 0 ⟨hF, hR, Or.inl ⟨h29, fun w _ => Nat.zero_le _⟩⟩)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.1.1.2.2.2.1]⟩)
    (fun j σ z hI => CI_upd22 I c j σ z hI) (fun j hj => CBODY_ht I W hW c j hj)
  have a3 : SHT W (St.ifLe (.v 25) (.c 0) (St.forL 22 (.v 20) CBODY))
      (fun σ => Frame I bk σ ∧ Rep I c σ ∧ σ 29 = 0)
      (fun σ => Frame I bk σ ∧ Rep I c σ ∧ ChkOK I c σ) (1 + 1 + (forCost I.n 1 100 + 0 + 2)) := by
    refine SHT.ifLe (by decide) (by decide) (fun σ _ => ⟨by simp [Ex.ok], h0W⟩) ?_ ?_
    · by_cases hE : c.HasEmpty
      · rintro σ ⟨⟨_, hR, _⟩, h25⟩
        exfalso; simp only [Ex.eval] at h25; rw [hR.2.2.1, if_pos hE] at h25; omega
      refine a2.mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨⟨hF, hR, hc⟩, _⟩
      refine ⟨hF, hR, ?_⟩
      rcases hc with ⟨h29, hall⟩ | ⟨h29, w0, hw0, _, h21, hmax⟩
      · have hemp : c.S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; have := hall w hw; have := w.isLt; omega
        refine ⟨fun _ => h29, fun h => ?_⟩
        exfalso; have h2 := h.2; rw [hemp] at h2; exact Finset.not_nonempty_empty h2
      · refine ⟨fun h => absurd ⟨hE, ⟨w0, hw0⟩⟩ h, fun h => ⟨h29, ?_⟩⟩
        rw [h21]
        have e : c.S.max' h.2 = w0 := by
          apply le_antisymm
          · apply Finset.max'_le; intro w hw; exact hmax w hw w.isLt
          · exact Finset.le_max' _ _ hw0
        rw [e]
    · rintro σ ⟨hF, hR, h29⟩ h25
      have hE : c.HasEmpty := by
        simp only [Ex.eval] at h25; rw [hR.2.2.1] at h25
        by_contra hc; rw [if_neg hc] at h25; omega
      exact ⟨hF, hR, fun _ => h29, fun h => absurd hE h.1⟩
  refine SHT.cost_le (SHT.seq a1 a3) ?_
  simp only [CKc]; omega

end KColoringFaster.ListBootstrap.Norm


