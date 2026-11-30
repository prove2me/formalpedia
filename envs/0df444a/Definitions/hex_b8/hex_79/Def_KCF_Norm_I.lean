-- Prove2me | Definitions.hex_b8.hex_79.Def_KCF_Norm_I
-- name    : KCF_Norm_I
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:15:23.90139+00:00
-- url     : https://prove2.me/theorems/b8791894-b71a-454d-b6c3-61554cebe07c
-- title:
--   Normalization program: propagation phase
-- statement:
--   Correctness of the propagation phase: starting from the initial state, the program performs steps of rule (ii) until a terminal state is reached (an empty list, or no singleton list), ending in the representation of the final state $t_{\mathrm{fin}}$ of the deterministic run.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_f7.hex_bf.Def_KCF_Norm_H

open Classical

namespace KColoringFaster.RAM

theorem SHT.pure {W : ℕ} {s : St} {A : Prop} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : A → SHT W s P Q T) : SHT W s (fun σ => A ∧ P σ) Q T := fun σ ⟨ha, hp⟩ => h ha σ hp

theorem SHT.ex {W : ℕ} {s : St} {α : Type*} {P : α → (ℕ → ℤ) → Prop} {Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ x, SHT W s (P x) Q T) : SHT W s (fun σ => ∃ x, P x σ) Q T :=
  fun σ ⟨x, hx⟩ => h x σ hx

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

def ScanOK (t : PropState I.n) (σ : ℕ → ℤ) : Prop :=
  (¬ Live I t → σ 27 = 0) ∧ (∀ h : Live I t, σ 27 = 1 ∧ σ 21 = ((sing I t).max' h.2).val)

noncomputable def SCc : ℕ := 10 + forCost I.n 1 100

theorem SCAN_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) :
    SHT W SCAN (fun σ => Frame I bk σ ∧ Rep I t σ) (fun σ => Frame I bk σ ∧ Rep I t σ ∧ ScanOK I t σ)
      (SCc I) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    change 1 < 2 ^ W; generalize Bg I = B at hW hBg; omega
  have hn2 : I.n + 2 < 2 ^ W := by generalize Bg I = B at hW hBg; omega
  have a1 : SHT W (.asg 27 (.c 0)) (fun σ => Frame I bk σ ∧ Rep I t σ) (SI I bk t 0) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR⟩
    obtain ⟨hF', hR'⟩ := FR_upd I t σ 27 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hF hR
    exact ⟨by norm_num, h0W, hF', hR', Or.inl ⟨by simp [Ex.eval], fun w _ => Nat.zero_le _⟩⟩
  have a2 := SHT.forL (W := W) (i := 22) (hi := .v 20) (body := SBODY) (P := SI I bk t 0) I.n (SI I bk t)
    (by norm_num) (by decide) hn2 (fun σ h => SI_upd22 I t 0 σ 0 h)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.1.1.2.2.2.1]⟩)
    (fun j σ z hI => SI_upd22 I t j σ z hI) (fun j hj => SBODY_ht I W hW t j hj)
  have a3 : SHT W (St.ifLe (.c 1) (.v 25) (.asg 27 (.c 0))) (fun σ => SI I bk t I.n σ ∧ σ 22 = I.n)
      (fun σ => Frame I bk σ ∧ Rep I t σ ∧ ScanOK I t σ) (1 + 1 + (2 + 0 + 2)) := by
    refine SHT.ifLe (by decide) (by decide) (fun σ _ => ⟨h1W, by simp [Ex.ok]⟩) ?_ ?_
    · apply SHT.asg (by decide)
      rintro σ ⟨⟨⟨hF, hR, _⟩, _⟩, h25⟩
      obtain ⟨hF', hR'⟩ := FR_upd I t σ 27 _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hF hR
      have hHE : t.HasEmpty := by
        simp only [Ex.eval] at h25; rw [hR.2.2.1] at h25
        by_contra hc; rw [if_neg hc] at h25; omega
      refine ⟨by norm_num, h0W, hF', hR', fun _ => by simp [Ex.eval], fun h => absurd hHE h.1⟩
    · rintro σ ⟨⟨hF, hR, hc⟩, _⟩ h25
      have hNE : ¬ t.HasEmpty := by
        simp only [Ex.eval] at h25; rw [hR.2.2.1] at h25
        intro hc; rw [if_pos hc] at h25; omega
      refine ⟨hF, hR, ?_⟩
      rcases hc with ⟨h27, hall⟩ | ⟨h27, w0, hw0, _, h21, hmax⟩
      · have hemp : sing I t = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; have := hall w hw; have := w.isLt; omega
        refine ⟨fun _ => h27, fun h => ?_⟩
        exfalso; have h2 := h.2; rw [hemp] at h2; exact Finset.not_nonempty_empty h2
      · refine ⟨fun h => absurd ⟨hNE, ⟨w0, hw0⟩⟩ h, fun h => ⟨h27, ?_⟩⟩
        rw [h21]
        have e : (sing I t).max' h.2 = w0 := by
          apply le_antisymm
          · apply Finset.max'_le; intro w hw; exact hmax w hw w.isLt
          · exact Finset.le_max' _ _ hw0
        rw [e]
  refine SHT.cost_le (SHT.seq a1 (SHT.seq a2 a3)) ?_
  simp only [SCc, Ex.size]; omega

/-- Loop invariant of phase 1: `k` more steps remain. -/
def P1I (bk : ℕ → Option ℤ) (t0 : PropState I.n) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ mt : ℕ × PropState I.n,
    (PropReach I.G t0 mt.1 mt.2 ∧ (∀ w, mt.2.L w ⊆ I.L w) ∧ R I mt.2 = k ∧
      mt.2 = (nxt I)^[mt.1] t0 ∧ mt.1 + k = R I t0) ∧
    (Frame I bk σ ∧ Rep I mt.2 σ ∧ ScanOK I mt.2 σ)

theorem loopBody_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t0 : PropState I.n) (k : ℕ) :
    SHT W (.seq STEP SCAN) (P1I I bk t0 (k + 1)) (P1I I bk t0 k) (STc I + SCc I) := by
  apply SHT.ex; rintro ⟨m, t⟩
  apply SHT.pure; rintro ⟨hreach, hsub, hR, hit, hmk⟩
  by_cases hl : Live I t
  · obtain ⟨c, hc, hn⟩ := nxt_live I t hl
    have hsubT : ∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S → t.L ⟨w, hw⟩ ⊆ LN I w := by
      intro w hw _; rw [LN_val I w hw]; exact hsub _
    refine SHT.seq ((STEP_ht (bk := bk) I W hW t _ c (max_mem_S I t hl) hc hl.1 hsubT).mono ?_ (fun _ h => h) le_rfl)
      ((SCAN_ht I W hW (stepSt I t ((sing I t).max' hl.2) c)).mono (fun σ h => ⟨h.1, h.2.1⟩) ?_ le_rfl)
    · rintro σ ⟨hF, hRep, hS⟩
      exact ⟨hF, hRep, (hS.2 hl).2⟩
    · rintro σ ⟨hF, hRep, hS⟩
      refine ⟨(m + 1, nxt I t), ⟨⟨t, hreach, nxt_step I t hl⟩, fun w => ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hn]; exact (stepSt_sub I t _ c w).trans (hsub w)
      · show R I (nxt I t) = k; have := R_live I t hl; have h' : R I t = k + 1 := hR; omega
      · show nxt I t = (nxt I)^[m + 1] t0
        rw [Function.iterate_succ_apply']; exact congrArg _ hit
      · show m + 1 + k = _; have h' : m + (k + 1) = _ := hmk; omega
      · rw [hn]; exact ⟨hF, hRep, hS⟩
  · intro σ _; exfalso; rw [R_dead I t hl] at hR; omega

/-- The final state of the deterministic process started at `t0`. -/
noncomputable def runF (t0 : PropState I.n) : PropState I.n := (nxt I)^[R I t0] t0

/-- The final state of the deterministic process. -/
noncomputable def tfin : PropState I.n := runF I (PropState.init I.L)

noncomputable def P1c : ℕ := SCc I + 4 + I.n * (STc I + SCc I + 4)

theorem phase1_gen_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t0 : PropState I.n) (hsub0 : ∀ w, t0.L w ⊆ I.L w) :
    SHT W phase1' (fun σ => Frame I bk σ ∧ Rep I t0 σ)
      (fun σ => ∃ m t, PropReach I.G t0 m t ∧ t.IsTerminal ∧
        (∀ w, t.L w ⊆ I.L w) ∧ Frame I bk σ ∧ Rep I t σ ∧ t = runF I t0) (P1c I) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    change 1 < 2 ^ W; generalize Bg I = B at hW hBg; omega
  have hl := SHT.loop (W := W) (a := .c 1) (b := .v 27) (s := .seq STEP SCAN) (P1I I bk t0)
    (Tb := STc I + SCc I) (by decide) (by decide) (fun _ _ _ => ⟨h1W, by simp [Ex.ok]⟩)
    (fun σ ⟨⟨m, t⟩, ⟨_, _, hR, _⟩, _, _, hS⟩ => by
      have hl : ¬ Live I t := fun h => by rw [R_live I t h] at hR; omega
      simp only [Ex.eval, hS.1 hl]; omega)
    (fun k σ ⟨⟨m, t⟩, ⟨_, _, hR, _⟩, _, _, hS⟩ => by
      have hl : Live I t := by by_contra h; rw [R_dead I t h] at hR; omega
      simp only [Ex.eval, (hS.2 hl).1]; omega)
    (fun k => loopBody_ht I W hW t0 k) (R I t0)
  refine SHT.cost_le (SHT.seq ((SCAN_ht I W hW t0).mono (fun _ h => h) ?_ le_rfl)
    (hl.mono (fun _ h => h) ?_ le_rfl)) ?_
  · rintro σ ⟨hF, hRep, hS⟩
    exact ⟨(0, t0), ⟨rfl, hsub0, rfl, rfl, by simp⟩, hF, hRep, hS⟩
  · rintro σ ⟨⟨m, t⟩, ⟨hreach, hsub, hR, hit, hmk⟩, hF, hRep, _⟩
    refine ⟨m, t, hreach, ?_, hsub, hF, hRep, ?_⟩
    · rw [terminal_iff]; intro h; rw [R_live I t h] at hR; omega
    · show t = runF I t0; unfold runF
      have hit' : t = (nxt I)^[m] t0 := hit
      have hmk' : m + 0 = R I t0 := hmk
      rw [hit']; congr 1
  · have h1 := R_le I t0
    have h2 : R I t0 * (STc I + SCc I + ((Ex.c 1).size + (Ex.v 27).size) + 2) ≤
        I.n * (STc I + SCc I + 4) := Nat.mul_le_mul h1 (by simp [Ex.size])
    have e1 : (Ex.c 1).size = 1 := rfl
    have e2 : (Ex.v 27).size = 1 := rfl
    simp only [P1c]
    omega

theorem phase1_ht (W : ℕ) (hW : Bg I < 2 ^ W) :
    SHT W phase1' (fun σ => Frame I bk σ ∧ Rep I (PropState.init I.L) σ)
      (fun σ => ∃ m t, PropReach I.G (PropState.init I.L) m t ∧ t.IsTerminal ∧
        (∀ w, t.L w ⊆ I.L w) ∧ Frame I bk σ ∧ Rep I t σ ∧ t = tfin I) (P1c I) :=
  phase1_gen_ht I W hW (PropState.init I.L) (fun _ => le_rfl)

end KColoringFaster.ListBootstrap.Norm


