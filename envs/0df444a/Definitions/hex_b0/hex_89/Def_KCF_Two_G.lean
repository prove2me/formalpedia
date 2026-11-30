-- Prove2me | Definitions.hex_b0.hex_89.Def_KCF_Two_G
-- name    : KCF_Two_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:33:27.145926+00:00
-- url     : https://prove2.me/theorems/b0890682-7eb0-4980-b75d-3f913d1ced77
-- title:
--   The 2-list-coloring program
-- statement:
--   The complete RAM program `TWO`: normalize the instance (Lemma 3.2), then repeat `ROUND` while the state is live, and output $[1]$ if no empty list was produced and $[0]$ otherwise. The file proves the Hoare triple
--
--   $$\{\text{input } \mathrm{encList}(I)\}\ \mathtt{TWO}\ \{\text{output } [\,[I \text{ is list-colourable}]\,]\}$$
--
--   for every instance whose lists have size at most $2$, with an explicit polynomial cost bound.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_29.hex_3a.Def_KCF_Two_F
import Definitions.hex_58.hex_3f.Def_KCF_Norm_N

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU
open KColoringFaster.ListBootstrap.Two

variable (I : ListInstance)

def OUT2 : St :=
  .seq (.asg 19 eBB) (.seq (.ite (.c 1) (.v 25) (.wr (.add (.v 19) (.c 1)) (.c 0))
    (.wr (.add (.v 19) (.c 1)) (.c 1))) (.wr (.v 19) (.c 1)))

def TWO : St := .seq phase0 (.seq phase1' (.seq CHK (.seq (.loop (.c 1) (.v 29) ROUND) OUT2)))

theorem OUT2_ht (W : ℕ) (hW : Bg I < 2 ^ W) (z : ℤ) :
    SHT W OUT2 (fun σ => Frame I noBk σ ∧ (1 ≤ σ 25 → z = 0) ∧ (¬ 1 ≤ σ 25 → z = 1))
      (PostS W [z]) 30 := by
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have hB := BB_ge64 I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by have := hv 1 (by omega); simpa using this
  have o1 : SHT W (.asg 19 eBB) (fun σ => Frame I noBk σ ∧ (1 ≤ σ 25 → z = 0) ∧ (¬ 1 ≤ σ 25 → z = 1))
      (fun σ => σ 19 = BB I ∧ (1 ≤ σ 25 → z = 0) ∧ (¬ 1 ≤ σ 25 → z = 1)) (5 + 1) := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hz⟩
    obtain ⟨hok, hev⟩ := eval_eBB I W hW σ hF
    refine ⟨by norm_num, hok, by simp [hev], ?_⟩
    rw [Function.update_of_ne (by norm_num)]; exact hz
  have wrz : ∀ y : ℤ, y.natAbs < 2 ^ W → SHT W (.wr (.add (.v 19) (.c 1)) (.c y))
      (fun σ => σ 19 = BB I) (fun σ => σ 19 = BB I ∧ σ (BB I + 1) = y) (3 + 1 + 1) := by
    intro y hy
    apply SHT.wr (by decide) (by simp [Ex.depth])
    intro σ h19
    have e : (Ex.add (.v 19) (.c 1)).eval σ = ((BB I + 1 : ℕ) : ℤ) := by
      simp only [Ex.eval, h19]; push_cast; ring
    refine ⟨⟨by simp [Ex.ok], h1W, ?_⟩, hy, ?_, ?_⟩
    · have e' : Ex.eval σ (Ex.v 19) + Ex.eval σ (Ex.c 1) = ((BB I + 1 : ℕ) : ℤ) := e
      rw [e']; exact hv _ (by omega)
    · rw [e]; exact_mod_cast (show 16 ≤ BB I + 1 by omega)
    · rw [e, Int.toNat_natCast]
      exact ⟨by rw [Function.update_of_ne (by omega)]; exact h19, by simp [Ex.eval]⟩
  have o2 : SHT W (.ite (.c 1) (.v 25) (.wr (.add (.v 19) (.c 1)) (.c 0)) (.wr (.add (.v 19) (.c 1)) (.c 1)))
      (fun σ => σ 19 = BB I ∧ (1 ≤ σ 25 → z = 0) ∧ (¬ 1 ≤ σ 25 → z = 1))
      (fun σ => σ 19 = BB I ∧ σ (BB I + 1) = z) (1 + 1 + (5 + 5 + 2)) := by
    refine SHT.ite (by decide) (by decide) (fun σ _ => ⟨h1W, by simp [Ex.ok]⟩) ?_ ?_
    · refine (SHT.pure (A := z = 0) (fun hz => (wrz 0 h0W).mono (fun σ h => h)
        (fun σ h => ⟨h.1, h.2.trans hz.symm⟩) le_rfl)).mono
        (fun σ ⟨⟨h19, hz0, _⟩, h25⟩ => ⟨hz0 (by simpa [Ex.eval] using h25), h19⟩) (fun _ h => h) le_rfl
    · refine (SHT.pure (A := z = 1) (fun hz => (wrz 1 h1W).mono (fun σ h => h)
        (fun σ h => ⟨h.1, h.2.trans hz.symm⟩) le_rfl)).mono
        (fun σ ⟨⟨h19, _, hz1⟩, h25⟩ => ⟨hz1 (by simpa [Ex.eval] using h25), h19⟩) (fun _ h => h) le_rfl
  have o3 : SHT W (.wr (.v 19) (.c 1)) (fun σ => σ 19 = BB I ∧ σ (BB I + 1) = z) (PostS W [z]) (1 + 1 + 1) := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨h19, hz⟩
    refine ⟨by simp [Ex.ok], h1W, by simp only [Ex.eval, h19]; exact_mod_cast (show 16 ≤ BB I by omega), ?_⟩
    simp only [Ex.eval, h19, Int.toNat_natCast]
    refine ⟨BB I, by rw [Function.update_of_ne (by omega)]; exact h19, by simp; omega, by omega, ?_,
      by simp, fun i hi => ?_⟩
    · have := hv (2 * BB I + 16) (by omega); rwa [Int.natAbs_natCast] at this
    · simp at hi; subst hi; rw [Function.update_of_ne (by omega)]; simpa using hz
  exact SHT.cost_le (SHT.seq o1 (SHT.seq o2 o3)) (by norm_num)

def TI (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ cf : PropState I.n × ℕ,
    (Good2 I cf.1 ∧ (ResCol I cf.1 ↔ ListColorable I) ∧ (Live2 I cf.1 → cf.1.S.card < cf.2) ∧
      remF2 I cf.2 cf.1 = k) ∧
    (Frame I noBk σ ∧ Rep I cf.1 σ ∧ ChkOK I cf.1 σ)

theorem TBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (h2 : MaxListLE 2 I) (k : ℕ) :
    SHT W ROUND (TI I (k + 1)) (TI I k) (RNc I) := by
  apply SHT.ex; rintro ⟨c, f⟩
  apply SHT.pure; rintro ⟨hg, hcol, hcard, hrem⟩
  cases f with
  | zero => intro σ _; exfalso; simp [remF2] at hrem
  | succ f =>
    have hl : Live2 I c := by
      by_contra h; simp only [remF2, if_neg h] at hrem; omega
    have hrem' : remF2 I f (g2 I c) = k := by simp only [remF2, if_pos hl] at hrem; omega
    refine (ROUND_ht I W hW h2 c hg hl).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hF, hR, hC⟩
    refine ⟨(g2 I c, f), ⟨g2_good I h2 c hl hg, (g2_col I h2 c hl hg).symm.trans hcol,
      fun hl' => ?_, hrem'⟩, hF, hR, hC⟩
    have h3 : c.S.card < f + 1 := hcard hl
    have := g2_card I c hl hg hl'.1
    show (g2 I c).S.card < f; omega

noncomputable def TC : ℕ :=
  (phase0pre.cost + forCost I.n 1 initBody.cost) + P1c I + CKc I +
    (1 + 1 + ((I.n + 1) * (RNc I + (1 + 1) + 2) + 2)) + 30

theorem TWO_ht (W : ℕ) (hW : Bg I < 2 ^ W) (h2 : MaxListLE 2 I) :
    SHT W TWO (PreS (encList I)) (PostS W [if ListColorable I then 1 else 0]) (TC I) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    change 1 < 2 ^ W; generalize Bg I = B at hW hBg; omega
  have h1 : SHT W phase1' (fun σ => Frame I noBk σ ∧ Rep I (PropState.init I.L) σ)
      (fun σ => Frame I noBk σ ∧ Rep I (tfin I) σ) (P1c I) := by
    refine (phase1_ht I W hW).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨m, t, _, _, _, hF, hR, rfl⟩
    exact ⟨hF, hR⟩
  have hc := CHK_ht (bk := noBk) I W hW (tfin I)
  have hl := SHT.loop (W := W) (a := .c 1) (b := .v 29) (s := ROUND) (TI I) (Tb := RNc I)
    (by decide) (by decide) (fun _ _ _ => ⟨h1W, by simp [Ex.ok]⟩)
    (fun σ ⟨⟨c, f⟩, ⟨_, _, hcard, hrem⟩, _, _, hC⟩ => by
      have hl : ¬ Live2 I c := by
        intro h
        cases f with
        | zero => have := hcard h; omega
        | succ f => simp only [remF2, if_pos h] at hrem; omega
      simp only [Ex.eval, hC.1 hl]; omega)
    (fun k σ ⟨⟨c, f⟩, ⟨_, _, hcard, hrem⟩, _, _, hC⟩ => by
      have hl : Live2 I c := by
        by_contra h
        cases f with
        | zero => simp [remF2] at hrem
        | succ f => simp only [remF2, if_neg h] at hrem; omega
      simp only [Ex.eval, (hC.2 hl).1]; omega)
    (fun k => TBODY_ht I W hW h2 k) (remF2 I (I.n + 1) (tfin I))
  have ho := OUT2_ht I W hW (if ListColorable I then 1 else 0)
  have hcard0 : (tfin I).S.card ≤ I.n := by
    have := Finset.card_le_univ (tfin I).S; simpa using this
  refine SHT.cost_le (SHT.seq (phase0_ht I W hW) (SHT.seq h1 (SHT.seq hc (SHT.seq
    (hl.mono (fun σ ⟨hF, hR, hC⟩ => ⟨(tfin I, I.n + 1), ⟨init_good I, init_col I,
      fun _ => show (tfin I).S.card < I.n + 1 by omega, rfl⟩, hF, hR, hC⟩) (fun _ h => h) le_rfl)
    (ho.mono ?_ (fun _ h => h) le_rfl))))) ?_
  · rintro σ ⟨⟨c, f⟩, ⟨hg, hcol, hcard, hrem⟩, hF, hR, hC⟩
    have hl : ¬ Live2 I c := by
      intro h
      cases f with
      | zero => have := hcard h; omega
      | succ f => simp only [remF2, if_pos h] at hrem; omega
    have hfc := final_col I c hl
    have h25 := hR.2.2.1
    refine ⟨hF, fun h => ?_, fun h => ?_⟩
    · have hE : c.HasEmpty := by by_contra hE; rw [if_neg hE] at h25; omega
      rw [if_neg (fun hLC => (hfc.mp (hcol.mpr hLC)) hE)]
    · have hE : ¬ c.HasEmpty := by intro hE; rw [if_pos hE] at h25; omega
      rw [if_pos (hcol.mp (hfc.mpr hE))]
  · have := remF2_le I (I.n + 1) (tfin I)
    have hm := Nat.mul_le_mul_right (RNc I + ((Ex.c 1).size + (Ex.v 29).size) + 2) this
    simp only [TC, Ex.size] at hm ⊢
    omega

end KColoringFaster.ListBootstrap.Norm


