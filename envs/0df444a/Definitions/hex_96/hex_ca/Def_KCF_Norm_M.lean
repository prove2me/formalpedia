-- Prove2me | Definitions.hex_96.hex_ca.Def_KCF_Norm_M
-- name    : KCF_Norm_M
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:51:38.556003+00:00
-- url     : https://prove2.me/theorems/96ca26ad-5bcc-4cd3-a071-22597ab18082
-- title:
--   Normalization program: full correctness
-- statement:
--   The full normalization program is correct: started on the encoding of a list instance $(G, L)$ it writes the encoding $\mathrm{encOutcome}(t_{\mathrm{fin}})$ of the outcome of the run of rule (ii), namely $[0]$ if an empty list was produced and otherwise the residual instance. The running time is $\mathrm{NC}(G, L)$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_fa.hex_4c.Def_KCF_Norm_L

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

noncomputable def P2c : ℕ := 40 + forCost I.n 1 (OBc I)

theorem len_out (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) :
    (encOutcome t).length ≤ 1 + 2 * LL I := by
  by_cases h : t.HasEmpty
  · simp [encOutcome, h]
  · rw [← pref_n I t h]; exact len_pref I t hsub I.n le_rfl

theorem phase2_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) :
    SHT W phase2 (fun σ => Frame I noBk σ ∧ Rep I t σ) (PostS W (encOutcome t)) (P2c I) := by
  have hB := BB_ge I
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv := hval_of I W hW
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by have := hv 1 (by omega); simpa using this
  have hlo := len_out I t hsub

  have s1 : SHT W (.asg 19 (.add (.add (.v 32) (.v 16)) (.c 16))) (fun σ => Frame I noBk σ ∧ Rep I t σ)
      (fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I) 6 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR⟩
    have f32 := hF.1.2.2.2.2.2.2.1
    have f16 := hF.1.1
    obtain ⟨hF', hR'⟩ := FR_upd I t σ 19 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
    refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_, ?_⟩, hF', hR', ?_⟩
    · simp only [Ex.eval, f32, f16]
      have := hv (EE I + I.n + I.n + I.n + LL I) (by omega); push_cast at this; exact this
    · change (16 : ℤ).natAbs < 2 ^ W; have := hv 16 (by omega); simpa using this
    · simp only [Ex.eval, f32, f16]
      have := hv (EE I + I.n + I.n + I.n + LL I + 16) (by omega); push_cast at this; exact this
    · simp only [Function.update_self, Ex.eval, f32, f16, hBB]; push_cast; ring

  have s2 : SHT W (.asg 28 (.add (.v 19) (.c 1))) (fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I)
      (fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I ∧ Buf (BB I) [] σ) 4 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR, h19⟩
    obtain ⟨hF', hR'⟩ := FR_upd I t σ 28 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
    refine ⟨by norm_num, ⟨by simp [Ex.ok], h1W, ?_⟩, hF', hR', ?_, ?_, fun i hi => by simp at hi⟩
    · simp only [Ex.eval, h19]; have := hv (BB I + 1) (by omega); push_cast at this; exact this
    · rw [Function.update_of_ne (by norm_num)]; exact h19
    · simp [Ex.eval, h19]

  let Q3 : (ℕ → ℤ) → Prop := fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I ∧ Buf (BB I) (encOutcome t) σ
  have s3 : SHT W (.ite (.c 1) (.v 25) (PUT (.c 0)) OUTL)
      (fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I ∧ Buf (BB I) [] σ) Q3
      ((Ex.c 1).size + (Ex.v 25).size + (((Ex.c 0).size + 6) + (7 + forCost I.n 1 (OBc I)) + 2)) := by
    let X : (ℕ → ℤ) → Prop := fun σ => Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I
    have hXm : ∀ σ a z, BB I + 1 ≤ a → X σ → X (Function.update σ a z) := by
      rintro σ a z ha ⟨hF, hR, h19⟩
      obtain ⟨hF', hR'⟩ := FR_high I t σ a z ha hF hR
      exact ⟨hF', hR', by rw [Function.update_of_ne (by omega)]; exact h19⟩
    have hX28 : ∀ σ z, X σ → X (Function.update σ 28 z) := by
      rintro σ z ⟨hF, hR, h19⟩
      obtain ⟨hF', hR'⟩ := FR_upd I t σ 28 z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
      exact ⟨hF', hR', by rw [Function.update_of_ne (by norm_num)]; exact h19⟩
    refine SHT.ite (by decide) (by decide) (fun σ _ => ⟨h1W, by simp [Ex.ok]⟩) ?_ ?_
    ·
      by_cases hE : t.HasEmpty
      · have p := PUT_ht W (BB I) (by omega) X (.c 0) [] 0 (by decide) hXm hX28
          (fun σ _ _ => ⟨h0W, rfl⟩) (hlenB I W hW _ (by simp))
        refine p.mono (fun σ ⟨⟨hF, hR, h19, hb⟩, _⟩ => ⟨⟨hF, hR, h19⟩, hb⟩) ?_ le_rfl
        rintro σ ⟨⟨hF, hR, h19⟩, hb⟩
        exact ⟨hF, hR, h19, by simpa [encOutcome, hE] using hb⟩
      · rintro σ ⟨⟨hF, hR, _, _⟩, h25⟩
        exfalso; simp only [Ex.eval] at h25; rw [hR.2.2.1, if_neg hE] at h25; omega
    · by_cases hE : t.HasEmpty
      · rintro σ ⟨⟨hF, hR, _, _⟩, h25⟩
        exfalso; simp only [Ex.eval] at h25; rw [hR.2.2.1, if_pos hE] at h25; omega
      · have p := PUT_ht W (BB I) (by omega) X (.c 1) [] 1 (by decide) hXm hX28
          (fun σ _ _ => ⟨h1W, rfl⟩) (hlenB I W hW _ (by simp))
        have hn2 : I.n + 2 < 2 ^ W := by
          have := hv (I.n + 2) (by omega); rwa [Int.natAbs_natCast] at this
        have hl := SHT.forL (W := W) (i := 21) (hi := .v 20) (body := OBODY)
          (P := fun σ => X σ ∧ Buf (BB I) ([] ++ [1]) σ) I.n (OI I t) (by norm_num) (by decide) hn2
          (fun σ ⟨⟨hF, hR, h19⟩, hb⟩ => by
            obtain ⟨hF', hR'⟩ := FR_upd I t σ 21 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
            refine ⟨hF', hR', by rw [Function.update_of_ne (by norm_num)]; exact h19, ?_⟩
            have : pref I t 0 = [] ++ [1] := by simp [pref]
            rw [this]; exact Buf_reg (BB I) hB _ σ 21 0 (by norm_num) (by norm_num) hb)
          (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.1.1.2.2.2.1]⟩)
          (fun j σ z ⟨hF, hR, h19, hb⟩ => by
            obtain ⟨hF', hR'⟩ := FR_upd I t σ 21 z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hR
            exact ⟨hF', hR', by rw [Function.update_of_ne (by norm_num)]; exact h19,
              Buf_reg (BB I) hB _ σ 21 z (by norm_num) (by norm_num) hb⟩)
          (fun j hj => OBODY_ht I W hW t hsub j hj)
        refine SHT.cost_le (SHT.seq (p.mono (fun σ ⟨⟨hF, hR, h19, hb⟩, _⟩ => ⟨⟨hF, hR, h19⟩, hb⟩)
          (fun _ h => h) le_rfl) (hl.mono (fun _ h => h) ?_ le_rfl)) ?_
        · rintro σ ⟨⟨hF, hR, h19, hb⟩, _⟩
          exact ⟨hF, hR, h19, by rw [← pref_n I t hE]; exact hb⟩
        · simp only [Ex.size]; omega

  have s4 : SHT W (.wr (.v 19) (.sub (.sub (.v 28) (.v 19)) (.c 1))) Q3 (PostS W (encOutcome t)) 7 := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨hF, hR, h19, h28, hb⟩
    have ev : (Ex.sub (.sub (.v 28) (.v 19)) (.c 1)).eval σ = (encOutcome t).length := by
      simp only [Ex.eval, h28, h19]; ring
    have e : σ 28 - σ 19 = ((1 + (encOutcome t).length : ℕ) : ℤ) := by rw [h28, h19]; push_cast; ring
    have ev' : Ex.eval σ ((Ex.v 28).sub (Ex.v 19)) - Ex.eval σ (Ex.c 1) = (encOutcome t).length := ev
    refine ⟨by simp [Ex.ok], ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, h1W, ?_⟩, ?_, ?_⟩
    · simp only [Ex.eval]; rw [e]; exact hv _ (by omega)
    · rw [ev']; exact hv _ (by omega)
    · simp only [Ex.eval, h19]; exact_mod_cast (show 16 ≤ BB I by omega)
    · rw [ev]; simp only [Ex.eval, h19, Int.toNat_natCast]
      refine ⟨BB I, by rw [Function.update_of_ne (by omega)]; exact h19, by omega, by omega, ?_,
        Function.update_self .., fun i hi => ?_⟩
      · have := hv (2 * BB I + 16) (by omega); rwa [Int.natAbs_natCast] at this
      · rw [Function.update_of_ne (by omega)]; exact hb i hi
  refine SHT.cost_le (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 s4))) ?_
  simp only [P2c, Ex.size]; omega

def normProg : St := .seq phase0 (.seq phase1' phase2)

noncomputable def NC : ℕ := (phase0pre.cost + forCost I.n 1 initBody.cost) + P1c I + P2c I

theorem normProg_ht (W : ℕ) (hW : Bg I < 2 ^ W) :
    SHT W normProg (PreS (encList I)) (PostS W (encOutcome (tfin I))) (NC I) := by
  have h1 : SHT W phase1' (fun σ => Frame I noBk σ ∧ Rep I (PropState.init I.L) σ)
      (fun σ => Frame I noBk σ ∧ Rep I (tfin I) σ) (P1c I) := by
    refine (phase1_ht I W hW).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨m, t, _, _, _, hF, hR, rfl⟩
    exact ⟨hF, hR⟩
  exact SHT.cost_le (SHT.seq (phase0_ht I W hW) (SHT.seq h1 (phase2_ht I W hW (tfin I) (tfin_sub I))))
    (by simp only [NC]; omega)

end KColoringFaster.ListBootstrap.Norm


