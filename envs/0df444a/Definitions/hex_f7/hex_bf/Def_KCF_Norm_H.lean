-- Prove2me | Definitions.hex_f7.hex_bf.Def_KCF_Norm_H
-- name    : KCF_Norm_H
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:41:17.657569+00:00
-- url     : https://prove2.me/theorems/f7bf5ef7-0beb-55b9-8868-cd46b051b279
-- title:
--   Normalization program: the deterministic propagation process
-- statement:
--   The deterministic run of rule (ii) executed by the program, which always fixes the largest remaining vertex with a singleton list; its number of remaining steps $R(t) \le n$; and the correctness of the scan body that locates that vertex.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_fa.hex_31.Def_KCF_Norm_G

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

/-! ## Ghost process: always fix the largest singleton vertex -/

variable (I : ListInstance) {bk : ℕ → Option ℤ}

noncomputable def sing (t : PropState I.n) : Finset (Fin I.n) := t.S.filter (fun w => (t.L w).card = 1)

def Live (t : PropState I.n) : Prop := ¬ t.HasEmpty ∧ (sing I t).Nonempty

theorem sing_card {t : PropState I.n} {w : Fin I.n} (h : w ∈ sing I t) : (t.L w).card = 1 :=
  (Finset.mem_filter.mp h).2

noncomputable def nxt (t : PropState I.n) : PropState I.n :=
  if h : Live I t then
    stepSt I t ((sing I t).max' h.2)
      (Classical.choose (Finset.card_eq_one.mp (sing_card I ((sing I t).max'_mem h.2))))
  else t

noncomputable def remF : ℕ → PropState I.n → ℕ
  | 0, _ => 0
  | f + 1, t => if Live I t then remF f (nxt I t) + 1 else 0

noncomputable def R (t : PropState I.n) : ℕ := remF I t.S.card t

theorem terminal_iff (t : PropState I.n) : t.IsTerminal ↔ ¬ Live I t := by
  unfold PropState.IsTerminal Live PropState.HasSingleton
  constructor
  · rintro (h | h) ⟨h1, ⟨w, hw⟩⟩
    · exact h1 h
    · obtain ⟨hS, hc⟩ := Finset.mem_filter.mp hw
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc
      exact h ⟨w, hS, c, hc⟩
  · intro h
    by_cases he : t.HasEmpty
    · exact Or.inl he
    · right; rintro ⟨w, hS, c, hc⟩
      exact h ⟨he, ⟨w, Finset.mem_filter.mpr ⟨hS, by rw [hc]; simp⟩⟩⟩

theorem nxt_live (t : PropState I.n) (h : Live I t) :
    ∃ c, t.L ((sing I t).max' h.2) = {c} ∧ nxt I t = stepSt I t ((sing I t).max' h.2) c := by
  refine ⟨_, Classical.choose_spec (Finset.card_eq_one.mp (sing_card I ((sing I t).max'_mem h.2))), ?_⟩
  simp only [nxt, dif_pos h]

theorem max_mem_S (t : PropState I.n) (h : Live I t) : (sing I t).max' h.2 ∈ t.S :=
  (Finset.mem_filter.mp ((sing I t).max'_mem h.2)).1

theorem nxt_card (t : PropState I.n) (h : Live I t) : (nxt I t).S.card + 1 = t.S.card := by
  obtain ⟨c, _, he⟩ := nxt_live I t h
  rw [he]; simp only [stepSt]
  exact Finset.card_erase_add_one (max_mem_S I t h)

theorem R_live (t : PropState I.n) (h : Live I t) : R I t = R I (nxt I t) + 1 := by
  unfold R; rw [← nxt_card I t h]; simp only [remF, if_pos h]

theorem R_dead (t : PropState I.n) (h : ¬ Live I t) : R I t = 0 := by
  unfold R; cases t.S.card <;> simp [remF, h]

theorem remF_le : ∀ (f : ℕ) (t : PropState I.n), remF I f t ≤ f
  | 0, _ => le_rfl
  | f + 1, t => by
    simp only [remF]; split_ifs
    · have := remF_le f (nxt I t); omega
    · omega

theorem R_le (t : PropState I.n) : R I t ≤ I.n := by
  have := remF_le I t.S.card t
  have := Finset.card_le_univ t.S
  simp only [Fintype.card_fin] at this
  unfold R; omega

theorem nxt_step (t : PropState I.n) (h : Live I t) : PropStep I.G t (nxt I t) := by
  obtain ⟨c, hc, he⟩ := nxt_live I t h
  rw [he]
  exact ⟨h.1, _, max_mem_S I t h, c, hc, rfl, rfl⟩

theorem stepSt_sub (t : PropState I.n) (v : Fin I.n) (c : ℕ) (w : Fin I.n) :
    (stepSt I t v c).L w ⊆ t.L w := by
  simp only [stepSt]; split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

/-! ## The scan for the largest live singleton -/

def SBODY : St := .ite (eDEAD (.v 22)) (.c 0)
  (St.ifEq (eCNT (.v 22)) (.c 1) (.seq (.asg 21 (.v 22)) (.asg 27 (.c 1))) .skip) .skip

def SCAN : St := St.seqs [.asg 27 (.c 0), St.forL 22 (.v 20) SBODY, St.ifLe (.c 1) (.v 25) (.asg 27 (.c 0))]

def phase1' : St := .seq SCAN (.loop (.c 1) (.v 27) (.seq STEP SCAN))

theorem eval_eCNT22 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I bk σ)
    (h : σ 22 = u) :
    (eCNT (.v 22)).eval σ = σ (EE I + I.n + I.n + u) ∧ (eCNT (.v 22)).ok W σ := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  have e : ((EE I : ℤ) + I.n + I.n + u) = ((EE I + I.n + I.n + u : ℕ) : ℤ) := by push_cast; ring
  constructor
  · simp only [eCNT, Ex.eval, h, hF.1.2.2.2.2.2.1]
    rw [e, Int.toNat_natCast]
  · simp only [eCNT, Ex.ok, Ex.eval, h, hF.1.2.2.2.2.2.1]
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_⟩
    · rw [e]; exact hv _ (by omega)
    · rw [e]; exact_mod_cast (show 16 ≤ EE I + I.n + I.n + u by omega)

/-- Scan invariant. -/
def SI (bk : ℕ → Option ℤ) (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I bk σ ∧ Rep I t σ ∧
  ((σ 27 = 0 ∧ ∀ w ∈ sing I t, j ≤ w.val) ∨
   (σ 27 = 1 ∧ ∃ w0 ∈ sing I t, w0.val < j ∧ σ 21 = w0.val ∧ ∀ w ∈ sing I t, w.val < j → w.val ≤ w0.val))

theorem FR_upd (t : PropState I.n) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : a < 64) (h16 : 16 ≤ a)
    (h1 : a ≠ 16) (h2 : a ≠ 17) (h3 : a ≠ 18) (h4 : a ≠ 20) (h5 : a ≠ 25) (h8 : a ≠ 30)
    (h9 : a ≠ 31) (h10 : a ≠ 32) (hF : Frame I bk σ) (hR : Rep I t σ) :
    Frame I bk (Function.update σ a z) ∧ Rep I t (Function.update σ a z) := by
  have hiB := iB_ge I σ
  exact ⟨Frame_upd I σ a z hF h1 h2 h3 h4 h8 h9 h10 (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)),
    Rep_upd_scalar I t σ a z ha h5 hR⟩

theorem SI_upd22 (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) (z : ℤ) (h : SI I bk t j σ) :
    SI I bk t j (Function.update σ 22 z) := by
  obtain ⟨hF, hR, hc⟩ := h
  obtain ⟨hF', hR'⟩ := FR_upd I t σ 22 z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
  refine ⟨hF', hR', ?_⟩
  simp only [Function.update_of_ne (show (27 : ℕ) ≠ 22 by norm_num),
    Function.update_of_ne (show (21 : ℕ) ≠ 22 by norm_num)]
  exact hc

theorem mem_sing_iff (t : PropState I.n) (σ : ℕ → ℤ) (hR : Rep I t σ) (j : ℕ) (hj : j < I.n) :
    (⟨j, hj⟩ : Fin I.n) ∈ sing I t ↔
      σ (EE I + I.n + j) = 0 ∧ σ (EE I + I.n + I.n + j) = 1 := by
  rw [hR.1 j hj]
  constructor
  · intro h
    obtain ⟨hS, hc⟩ := Finset.mem_filter.mp h
    rw [if_pos hS, (hR.2.1 j hj hS).2, hc]; simp
  · rintro ⟨h1, h2⟩
    by_cases hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S
    · rw [(hR.2.1 j hj hS).2] at h2
      exact Finset.mem_filter.mpr ⟨hS, by exact_mod_cast h2⟩
    · rw [if_neg hS] at h1; exact absurd h1 one_ne_zero

theorem SI_skip (t : PropState I.n) (j : ℕ) (hj : j < I.n) (σ : ℕ → ℤ) (h : SI I bk t j σ)
    (hn : (⟨j, hj⟩ : Fin I.n) ∉ sing I t) : SI I bk t (j + 1) σ := by
  obtain ⟨hF, hR, hc | ⟨h27, w0, hw0, hlt, h21, hmax⟩⟩ := h
  · refine ⟨hF, hR, Or.inl ⟨hc.1, fun w hw => ?_⟩⟩
    have := hc.2 w hw
    rcases Nat.lt_or_ge j w.val with h' | h'
    · omega
    · exfalso; apply hn; have : w = ⟨j, hj⟩ := Fin.ext (show w.val = j by omega)
      rw [← this]; exact hw
  · refine ⟨hF, hR, Or.inr ⟨h27, w0, hw0, by omega, h21, fun w hw hwl => ?_⟩⟩
    rcases Nat.lt_or_ge w.val j with h' | h'
    · exact hmax w hw h'
    · exfalso; apply hn; have : w = ⟨j, hj⟩ := Fin.ext (show w.val = j by omega)
      rw [← this]; exact hw

theorem SBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (j : ℕ) (hj : j < I.n) :
    SHT W SBODY (fun σ => SI I bk t j σ ∧ σ 22 = j) (fun σ => SI I bk t (j + 1) σ ∧ σ 22 = j) 100 := by
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    have := lin_le_Bg I 100 (by norm_num); change 1 < 2 ^ W; generalize Bg I = B at hW this
    omega
  refine SHT.cost_le (SHT.ite (T1 := (eCNT (.v 22)).size + (Ex.c 1).size +
      (((Ex.c 1).size + (eCNT (.v 22)).size + ((2 + 2) + 0 + 2)) + 0 + 2)) (T2 := 0)
    (by decide) (by decide) ?_ ?_ ?_) (by decide)
  · rintro σ ⟨hS, h22⟩
    exact ⟨(eval_eDEAD22 I W hW σ j hj hS.1 h22).2, h0W⟩
  · apply SHT.ifEq (T1 := 2 + 2) (T2 := 0) (by decide) (by decide)
    · rintro σ ⟨⟨hS, h22⟩, _⟩
      exact ⟨(eval_eCNT22 I W hW σ j hj hS.1 h22).2, h1W⟩
    · have hmid : SHT W (.asg 21 (.v 22))
          (fun σ => ((SI I bk t j σ ∧ σ 22 = j) ∧ (eDEAD (.v 22)).eval σ ≤ (Ex.c 0).eval σ) ∧
            (eCNT (.v 22)).eval σ = (Ex.c 1).eval σ)
          (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 22 = j ∧ σ 21 = j ∧ (⟨j, hj⟩ : Fin I.n) ∈ sing I t ∧
            (∀ w ∈ sing I t, w.val < j → w.val ≤ j)) (2) := by
        apply SHT.asg (by decide)
        rintro σ ⟨⟨⟨hS, h22⟩, hd⟩, hc⟩
        obtain ⟨hF, hR, _⟩ := hS
        rw [(eval_eDEAD22 I W hW σ j hj hF h22).1] at hd
        rw [(eval_eCNT22 I W hW σ j hj hF h22).1] at hc
        simp only [Ex.eval] at hd hc
        have hb : σ (EE I + I.n + j) = 0 := by
          have := hR.1 j hj; split_ifs at this <;> omega
        have hmem := (mem_sing_iff I t σ hR j hj).mpr ⟨hb, hc⟩
        obtain ⟨hF', hR'⟩ := FR_upd I t σ 21 (σ 22) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hF hR
        refine ⟨by norm_num, by simp [Ex.ok], hF', hR', ?_, ?_, hmem, fun w _ hw => by omega⟩
        · rw [Function.update_of_ne (by norm_num)]; exact h22
        · simp only [Ex.eval, Function.update_self]; exact h22
      refine SHT.seq hmid ?_
      apply SHT.asg (by decide)
      rintro σ ⟨hF, hR, h22, h21, hmem, hmax⟩
      obtain ⟨hF', hR'⟩ := FR_upd I t σ 27 _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hF hR
      refine ⟨by norm_num, h1W, ⟨hF', hR', Or.inr ⟨?_, ⟨j, hj⟩, hmem, by simp, ?_,
        fun w _ hw => by simp at hw ⊢; omega⟩⟩, ?_⟩
      · simp [Ex.eval]
      · rw [Function.update_of_ne (by norm_num)]; exact h21
      · rw [Function.update_of_ne (by norm_num)]; exact h22
    · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨hS, h22⟩, hd⟩, hc⟩
      rw [(eval_eCNT22 I W hW σ j hj hS.1 h22).1] at hc
      simp only [Ex.eval] at hc
      refine ⟨SI_skip I t j hj σ hS ?_, h22⟩
      intro hm; exact hc ((mem_sing_iff I t σ hS.2.1 j hj).mp hm).2
  · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
    rintro σ ⟨⟨hS, h22⟩, hd⟩
    rw [(eval_eDEAD22 I W hW σ j hj hS.1 h22).1] at hd
    simp only [Ex.eval] at hd
    refine ⟨SI_skip I t j hj σ hS ?_, h22⟩
    intro hm; have := ((mem_sing_iff I t σ hS.2.1 j hj).mp hm).1; omega

end KColoringFaster.ListBootstrap.Norm


