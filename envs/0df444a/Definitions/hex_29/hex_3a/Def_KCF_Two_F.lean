-- Prove2me | Definitions.hex_29.hex_3a.Def_KCF_Two_F
-- name    : KCF_Two_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:52.875848+00:00
-- url     : https://prove2.me/theorems/293a1610-41bc-59a0-bcb9-0ace414d65c1
-- title:
--   One round of the 2-list-coloring program
-- statement:
--   The RAM statement `ROUND`: snapshot the state, restrict the largest remaining vertex $v$ to its smaller colour, run singleton propagation; if a conflict (empty list) arises, restore the snapshot, restrict $v$ to its larger colour and propagate again; finally re-run the liveness check. The file proves that `ROUND` transforms the representation of a live state $c$ into the representation of the ghost round $g_2(c)$, in polynomial time.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_61.hex_64.Def_KCF_Two_E

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU
open KColoringFaster.ListBootstrap.Two

variable (I : ListInstance)

def RETRY : St := .seq RESTORE (.seq (.asg 25 (.c 0)) (.seq CHK (.seq (RST 1) phase1')))

def ROUND : St :=
  .seq SNAP (.seq (RST 2) (.seq phase1' (.seq (St.ifLe (.c 1) (.v 25) RETRY) CHK)))

theorem g2_eq (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c) (hl : Live2 I c) :
    g2 I c = if (runF I (restrict I c (c.S.max' hl.2) (colN I (c.S.max' hl.2).val 0))).HasEmpty
      then runF I (restrict I c (c.S.max' hl.2) (colN I (c.S.max' hl.2).val 1))
      else runF I (restrict I c (c.S.max' hl.2) (colN I (c.S.max' hl.2).val 0)) := by
  obtain ⟨hsz, hL⟩ := two_full I h2 c hg hl.1 _ (Finset.max'_mem _ _)
  have kmin : ∀ (s : Finset ℕ) (hs : s.Nonempty), s = LN I (c.S.max' hl.2).val →
      s.min' hs = colN I (c.S.max' hl.2).val 0 := by
    rintro s hs rfl; exact min'_LN I _ hsz hs
  have kmax : ∀ (s : Finset ℕ) (hs : s.Nonempty), s = LN I (c.S.max' hl.2).val →
      s.max' hs = colN I (c.S.max' hl.2).val 1 := by
    rintro s hs rfl; exact max'_LN I _ hsz hs
  unfold g2; rw [dif_pos hl, kmin _ _ hL, kmax _ _ hL]

noncomputable def RNc : ℕ := 2 * forCost (MM I) 5 12 + 2 * P1c I + 2 * CKc I + 100

theorem ROUND_ht (W : ℕ) (hW : Bg I < 2 ^ W) (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c)
    (hl : Live2 I c) :
    SHT W ROUND (fun σ => Frame I noBk σ ∧ Rep I c σ ∧ ChkOK I c σ)
      (fun σ => Frame I noBk σ ∧ Rep I (g2 I c) σ ∧ ChkOK I (g2 I c) σ) (RNc I) := by
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by have := hv 1 (by omega); simpa using this
  have hB := BB_ge64 I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hMM : MM I = I.n + I.n + LL I := rfl
  set v := c.S.max' hl.2 with hvdef
  have hvS : v ∈ c.S := Finset.max'_mem _ _
  obtain ⟨hsz, hL⟩ := two_full I h2 c hg hl.1 v hvS
  have hmem : ∀ k, k < 2 → colN I v.val k ∈ c.L v := by
    intro k hk; rw [hL, ← image_colN]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  intro σ0 ⟨hF0, hR0, hC0⟩
  have h21 : σ0 21 = v.val := (hC0.2 hl).2
  have h25 : σ0 25 = 0 := by rw [hR0.2.2.1, if_neg hl.1]
  set g : ℕ → ℤ := fun i => σ0 (EE I + I.n + i) with hgdef
  set bkg := bkOf g (MM I) with hbkg
  have hRc : ∀ σ, RegEq I g σ → σ 25 = 0 → Rep I c σ := fun σ hr h25' =>
    Rep_congr I c σ0 σ hR0 (fun i hi => hr i hi) (h25'.trans h25.symm)
  let X : (ℕ → ℤ) → Prop := fun σ => σ 21 = v.val ∧ σ 25 = 0
  have s1 := SNAP_ht (bk := noBk) I W hW g X
    (fun σ z ⟨a, b⟩ => ⟨by rw [Function.update_of_ne (by norm_num)]; exact a,
      by rw [Function.update_of_ne (by norm_num)]; exact b⟩)
    (fun σ a z ha ⟨h1, h2'⟩ => ⟨by rw [Function.update_of_ne (by omega)]; exact h1,
      by rw [Function.update_of_ne (by omega)]; exact h2'⟩)
  have s2 := RST_ht (bk := bkg) I W hW h2 c hg hl.1 v hvS 1 (by norm_num) 2 (by norm_num)
  have tA_sub := restrict_sub I c v (colN I v.val (1 - 1)) hg.1 (hmem _ (by norm_num))
  have s3 := phase1_gen_ht (bk := bkg) I W hW _ tA_sub
  have tB_sub := restrict_sub I c v (colN I v.val (1 - 0)) hg.1 (hmem _ (by norm_num))
  have s3' := phase1_gen_ht (bk := bkg) I W hW _ tB_sub
  set tA := restrict I c v (colN I v.val (1 - 1)) with htA
  set tB := restrict I c v (colN I v.val (1 - 0)) with htB
  have hg2 : g2 I c = if (runF I tA).HasEmpty then runF I tB else runF I tA := by
    rw [g2_eq I h2 c hg hl]

  have r1 := RESTORE_ht I W hW g
  have r2 : SHT W (.asg 25 (.c 0)) (fun σ => Frame I bkg σ ∧ RegEq I g σ)
      (fun σ => Frame I bkg σ ∧ Rep I c σ) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hr⟩
    refine ⟨by norm_num, h0W, Frame_upd I σ 25 0 hF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by have := iB_ge I σ; omega))
      (Or.inl (by omega)), hRc _ (RegEq_upd I g σ 25 _ hr (Or.inl (by omega))) (by simp [Ex.eval])⟩
  have r3 := CHK_ht (bk := bkg) I W hW c
  have s2' := RST_ht (bk := bkg) I W hW h2 c hg hl.1 v hvS 0 (by norm_num) 1 (by norm_num)
  have retry : SHT W RETRY (fun σ => Frame I bkg σ ∧ Rep I (runF I tA) σ)
      (fun σ => Frame I bkg σ ∧ Rep I (runF I tB) σ)
      (forCost (MM I) eM.size 12 + (2 + (CKc I + (30 + P1c I)))) := by
    refine SHT.seq (r1.mono (fun σ h => h.1) (fun _ h => h) le_rfl) (SHT.seq r2 (SHT.seq r3 (SHT.seq
      (s2'.mono (fun σ ⟨hF, hR, hC⟩ => ⟨hF, hR, (hC.2 hl).2⟩) (fun _ h => h) le_rfl)
      (s3'.mono (fun _ h => h) ?_ le_rfl))))
    rintro σ ⟨m, t, -, -, -, hF, hR, ht⟩; rw [ht] at hR; exact ⟨hF, hR⟩
  have s4 : SHT W (St.ifLe (.c 1) (.v 25) RETRY) (fun σ => Frame I bkg σ ∧ Rep I (runF I tA) σ)
      (fun σ => Frame I bkg σ ∧ Rep I (g2 I c) σ)
      (1 + 1 + ((forCost (MM I) eM.size 12 + (2 + (CKc I + (30 + P1c I)))) + 0 + 2)) := by
    refine SHT.ifLe (by decide) (by decide) (fun σ _ => ⟨h1W, by simp [Ex.ok]⟩) ?_ ?_
    · by_cases hEA : (runF I tA).HasEmpty
      · refine retry.mono (fun σ h => h.1) ?_ le_rfl
        rintro σ ⟨hF, hR⟩; rw [hg2, if_pos hEA]; exact ⟨hF, hR⟩
      · rintro σ ⟨⟨_, hR⟩, h25'⟩
        exfalso; simp only [Ex.eval] at h25'; rw [hR.2.2.1, if_neg hEA] at h25'; omega
    · rintro σ ⟨hF, hR⟩ h25'
      have hEA : ¬ (runF I tA).HasEmpty := by
        intro hE; simp only [Ex.eval] at h25'; rw [hR.2.2.1, if_pos hE] at h25'; omega
      rw [hg2, if_neg hEA]; exact ⟨hF, hR⟩
  have s5 := CHK_ht (bk := bkg) I W hW (g2 I c)
  have main : SHT W ROUND (fun σ => Frame I noBk σ ∧ RegEq I g σ ∧ X σ)
      (fun σ => Frame I noBk σ ∧ Rep I (g2 I c) σ ∧ ChkOK I (g2 I c) σ) (RNc I) := by
    refine SHT.cost_le (SHT.seq (s1.mono (fun σ h => h) (fun _ h => h) le_rfl) (SHT.seq
      (s2.mono (fun σ ⟨hF, hr, h21', h25'⟩ => ⟨hF, hRc σ hr h25', h21'⟩) (fun _ h => h) le_rfl)
      (SHT.seq (s3.mono (fun _ h => h)
        (fun σ ⟨_, _, _, _, _, hF, hR, ht⟩ => ⟨hF, by rw [ht] at hR; exact hR⟩) le_rfl)
        (SHT.seq s4 (s5.mono (fun _ h => h) (fun σ ⟨hF, hR, hC⟩ =>
          ⟨Frame_weak I noBk σ hF (fun i z hz => by simp [noBk] at hz), hR, hC⟩) le_rfl))))) ?_
    simp only [RNc, eM, Ex.size, Nat.reduceAdd]; omega
  exact main σ0 ⟨hF0, fun i _ => rfl, h21, h25⟩

end KColoringFaster.ListBootstrap.Norm


