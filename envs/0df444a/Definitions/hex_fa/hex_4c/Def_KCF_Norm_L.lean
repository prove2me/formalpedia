-- Prove2me | Definitions.hex_fa.hex_4c.Def_KCF_Norm_L
-- name    : KCF_Norm_L
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:40:52.963199+00:00
-- url     : https://prove2.me/theorems/fa4ca853-249d-4f45-8076-585f36a3e7af
-- title:
--   Normalization program: emitting one vertex
-- statement:
--   Correctness of the output code for one vertex: a deleted vertex is emitted as $0$, a remaining vertex $v$ as $1$ followed by $|L(v)|$ and the elements of $L(v)$ in increasing order.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_3c.hex_91.Def_KCF_Norm_K

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

def EBODY : St := .ite (eDEL kIdx) (.c 0) (PUT (eIN kIdx)) .skip
def ALIVE : St := St.seqs [PUT (.c 1), PUT (eCNT (.v 21)), .asg 33 (eOFF (.v 21)), .asg 34 (eIN (.v 33)),
  St.forL 23 (.v 34) EBODY]
def OBODY : St := .ite (eDEAD (.v 21)) (.c 0) ALIVE (PUT (.c 0))
def OUTL : St := .seq (PUT (.c 1)) (St.forL 21 (.v 20) OBODY)
def phase2 : St := St.seqs [.asg 19 (.add (.add (.v 32) (.v 16)) (.c 16)), .asg 28 (.add (.v 19) (.c 1)),
  .ite (.c 1) (.v 25) (PUT (.c 0)) OUTL, .wr (.v 19) (.sub (.sub (.v 28) (.v 19)) (.c 1))]

variable (I : ListInstance)

theorem hval_of (W : ℕ) (hW : Bg I < 2 ^ W) :
    ∀ z : ℕ, z ≤ 100 * LL I + 500 → ((z : ℤ)).natAbs < 2 ^ W := by
  have hBg := lin_le_Bg I 1000 (by norm_num)
  have hLσ := LL_le_σ I
  intro z hz; rw [Int.natAbs_natCast]
  generalize Bg I = B at hW hBg; omega

theorem eval_arr (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (base r u off : ℕ) (hr : 16 ≤ r) (hb : 16 ≤ base)
    (hF : σ base = (off : ℤ)) (h : σ r = u) (hbd : off + u ≤ 100 * LL I + 500) (h16 : 16 ≤ off + u) :
    (Ex.rd (.add (.v base) (.v r))).eval σ = σ (off + u) ∧ (Ex.rd (.add (.v base) (.v r))).ok W σ := by
  have e : ((off : ℤ) + u) = ((off + u : ℕ) : ℤ) := by push_cast; ring
  constructor
  · simp only [Ex.eval, h, hF]; rw [e, Int.toNat_natCast]
  · simp only [Ex.ok, Ex.eval, h, hF]
    refine ⟨⟨hb, hr, ?_⟩, ?_⟩
    · rw [e]; exact hval_of I W hW _ hbd
    · rw [e]; exact_mod_cast h16

theorem eDEAD_21 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I noBk σ)
    (h : σ 21 = u) :
    (eDEAD (.v 21)).eval σ = σ (EE I + I.n + u) ∧ (eDEAD (.v 21)).ok W σ := by
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have := eval_arr I W hW σ 30 21 u (EE I + I.n) (by norm_num) (by norm_num) hF.1.2.2.2.2.1 h
    (by omega) (by omega)
  exact this

theorem eCNT_21 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I noBk σ)
    (h : σ 21 = u) :
    (eCNT (.v 21)).eval σ = σ (EE I + I.n + I.n + u) ∧ (eCNT (.v 21)).ok W σ := by
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  exact eval_arr I W hW σ 31 21 u (EE I + I.n + I.n) (by norm_num) (by norm_num) hF.1.2.2.2.2.2.1 h
    (by omega) (by omega)

theorem eOFF_21 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I noBk σ)
    (h : σ 21 = u) :
    (eOFF (.v 21)).eval σ = offN I u ∧ (eOFF (.v 21)).ok W σ := by
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have := eval_arr I W hW σ 18 21 u (EE I) (by norm_num) (by norm_num) hF.1.2.2.1 h (by omega) (by omega)
  rw [hF.2.1 u hu] at this; exact this

theorem eIN_33 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I noBk σ)
    (h : σ 33 = offN I u) :
    (eIN (.v 33)).eval σ = szN I u ∧ (eIN (.v 33)).ok W σ := by
  have hnL := n_le_LL I
  have hiB : iB I = 16 * LL I + 64 := by unfold iB inBase; ring
  have := offN_mono I (show u + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this
  refine ⟨eval_eIN33 I σ u hu hF h, ?_⟩
  exact (eval_arr I W hW σ 17 33 (offN I u) (iB I) (by norm_num) (by norm_num) hF.1.2.1 h
    (by omega) (by omega)).2

def XO (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I ∧ σ 21 = j

theorem BB_ge : 64 ≤ BB I := by unfold BB EE iB inBase; omega

theorem XO_high (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : BB I + 1 ≤ a)
    (h : XO I t j σ) : XO I t j (Function.update σ a z) := by
  obtain ⟨hF, hR, h19, h21⟩ := h
  obtain ⟨hF', hR'⟩ := FR_high I t σ a z ha hF hR
  have := BB_ge I
  refine ⟨hF', hR', ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)] <;> assumption

theorem XO_reg (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ)
    (ha : a = 23 ∨ a = 28 ∨ a = 33 ∨ a = 34) (h : XO I t j σ) : XO I t j (Function.update σ a z) := by
  obtain ⟨hF, hR, h19, h21⟩ := h
  obtain ⟨hF', hR'⟩ := FR_upd I t σ a z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hF hR
  refine ⟨hF', hR', ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)] <;> assumption

theorem Buf_reg (B : ℕ) (hB : 64 ≤ B) (l : List ℤ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : a < 64) (ha28 : a ≠ 28)
    (h : Buf B l σ) : Buf B l (Function.update σ a z) := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h.1, fun i hi => ?_⟩
  rw [Function.update_of_ne (by omega)]; exact h.2 i hi

def EI (t : PropState I.n) (j k : ℕ) (σ : ℕ → ℤ) : Prop :=
  XO I t j σ ∧ σ 33 = offN I j ∧ σ 34 = szN I j ∧
  Buf (BB I) (pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j k) σ

theorem len_inner (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) (j k : ℕ) (hj : j < I.n)
    (hk : k ≤ szN I j) :
    (pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j k).length ≤ 2 + 2 * LL I := by
  have h1 := pref_len I t hsub j
  have h2 := EL_len I t j k
  have h3 := offN_mono I (show j + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at h3
  have h4 := n_le_LL I
  have h5 : 1 ≤ offN I 0 := by simp [offN]
  simp only [List.length_append, List.length_cons]
  omega

theorem colN_bound (W : ℕ) (hW : Bg I < 2 ^ W) (j k : ℕ) (hj : j < I.n) (hk : k < szN I j) :
    (((colN I j k : ℕ) : ℤ)).natAbs < 2 ^ W := by
  have := input_le_Bg I (offN I j + 1 + k)
  rw [encList_col I j k hj hk] at this
  omega

theorem tLN_eq_curSet (t : PropState I.n) (σ : ℕ → ℤ) (hR : Rep I t σ) (j : ℕ) (hj : j < I.n)
    (hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S) : tLN I t j = curSet I σ j := by
  simp only [tLN, hj, dif_pos]; exact (hR.2.1 j hj hS).1

theorem EBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w)
    (j : ℕ) (hj : j < I.n) (hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S) (k : ℕ) (hk : k < szN I j) :
    SHT W EBODY (fun σ => EI I t j k σ ∧ σ 23 = k) (fun σ => EI I t j (k + 1) σ ∧ σ 23 = k) 100 := by
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have hB := BB_ge I
  have hlen : BB I + 1 + (pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j k).length + 2 < 2 ^ W := by
    have := len_inner I t hsub j k hj hk.le
    have h2 := hval_of I W hW (BB I + 1 + (pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j k).length + 2)
      (by unfold BB; have := n_le_LL I; have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
          omega)
    rwa [Int.natAbs_natCast] at h2
  refine SHT.cost_le (SHT.ite (T1 := (eIN kIdx).size + 6) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_)
    (by decide)
  · rintro σ ⟨⟨hX, h33, _, _⟩, h23⟩
    exact ⟨(ok_kIdx I W hW σ j k hj hk hX.1 h33 h23).1, h0W⟩
  · have hP := PUT_ht W (BB I) (by omega)
      (fun σ => XO I t j σ ∧ σ 33 = offN I j ∧ σ 34 = szN I j ∧ σ 23 = k ∧ σ (DA I j k) = 0)
      (eIN kIdx) _ ((colN I j k : ℕ) : ℤ) (by decide)
      (fun σ a z ha ⟨hX, h33, h34, h23, h0⟩ => by
        have := DA_lt I j k hj hk
        have := BB_ge I
        have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
        refine ⟨XO_high I t j σ a z ha hX, ?_, ?_, ?_, ?_⟩ <;>
          rw [Function.update_of_ne (by omega)] <;> assumption)
      (fun σ z ⟨hX, h33, h34, h23, h0⟩ => by
        have := DA_lt I j k hj hk
        have := iB_ge I σ
        have hEE : EE I = iB I + LL I := rfl
        refine ⟨XO_reg I t j σ 28 z (by omega) hX, ?_, ?_, ?_, ?_⟩ <;>
          rw [Function.update_of_ne (by omega)] <;> assumption)
      (fun σ ⟨hX, h33, _, h23, _⟩ _ => ⟨(ok_kIdx I W hW σ j k hj hk hX.1 h33 h23).2.1,
        eval_eIN_kIdx I σ j k hj hk hX.1 h33 h23⟩)
      hlen
    refine hP.mono ?_ ?_ le_rfl
    · rintro σ ⟨⟨⟨hX, h33, h34, hb⟩, h23⟩, hle⟩
      rw [eval_eDEL I σ j k hX.1 h33 h23] at hle; simp only [Ex.eval] at hle
      have hb2 := hX.2.1.2.2.2 j hj k hk
      exact ⟨⟨hX, h33, h34, h23, by unfold DA at hle ⊢; omega⟩, hb⟩
    · rintro σ ⟨⟨hX, h33, h34, h23, h0⟩, hb⟩
      refine ⟨⟨hX, h33, h34, ?_⟩, h23⟩
      have hm : colN I j k ∈ tLN I t j := by
        rw [tLN_eq_curSet I t σ hX.2.1 j hj hS]; exact colN_mem_curSet I σ j k hk h0
      rw [EL_succ, if_pos hm]; simpa using hb
  · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
    rintro σ ⟨⟨⟨hX, h33, h34, hb⟩, h23⟩, hle⟩
    rw [eval_eDEL I σ j k hX.1 h33 h23] at hle; simp only [Ex.eval] at hle
    refine ⟨⟨hX, h33, h34, ?_⟩, h23⟩
    have hm : colN I j k ∉ tLN I t j := by
      rw [tLN_eq_curSet I t σ hX.2.1 j hj hS]; exact colN_not_mem_curSet I σ j k hk (by omega)
    rw [EL_succ, if_neg hm]; simpa using hb

theorem encFinset_eq (s : Finset ℕ) :
    encFinset s = (s.card : ℤ) :: (s.sort (· ≤ ·)).map (fun x => ((x : ℕ) : ℤ)) := by
  unfold encFinset; congr 1
  generalize s.sort (· ≤ ·) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp_all

theorem len_pref (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) (j : ℕ) (hj : j ≤ I.n) :
    (pref I t j).length ≤ 1 + 2 * LL I := by
  have h1 := pref_len I t hsub j
  have h3 := offN_mono I hj; rw [offN_n] at h3
  have h4 := n_le_LL I
  omega

theorem hlenB (W : ℕ) (hW : Bg I < 2 ^ W) (l : List ℤ) (hl : l.length ≤ 3 + 2 * LL I) :
    BB I + 1 + l.length + 2 < 2 ^ W := by
  have h2 := hval_of I W hW (BB I + 1 + l.length + 2)
    (by unfold BB; have := n_le_LL I; have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
        omega)
  rwa [Int.natAbs_natCast] at h2

noncomputable def ALc : ℕ := 30 + forCost (LL I) 1 100

theorem ALIVE_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w)
    (j : ℕ) (hj : j < I.n) (hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S) :
    SHT W ALIVE (fun σ => XO I t j σ ∧ Buf (BB I) (pref I t j) σ)
      (fun σ => XO I t j σ ∧ Buf (BB I) (pref I t (j + 1)) σ) (ALc I) := by
  have hB := BB_ge I
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by have := hval_of I W hW 1 (by omega); simpa using this
  have hlp := len_pref I t hsub j hj.le
  have hcard : (tLN I t j).card ≤ szN I j := by
    simp only [tLN, hj, dif_pos]; rw [szN, LN_val I j hj]; exact Finset.card_le_card (hsub _)
  have hszL := szN_le_LL I j hj
  have p1 := PUT_ht W (BB I) (by omega) (XO I t j) (.c 1) (pref I t j) 1 (by decide)
    (fun σ a z ha h => XO_high I t j σ a z ha h) (fun σ z h => XO_reg I t j σ 28 z (by omega) h)
    (fun σ _ _ => ⟨h1W, rfl⟩) (hlenB I W hW _ (by omega))
  have p2 := PUT_ht W (BB I) (by omega) (XO I t j) (eCNT (.v 21)) (pref I t j ++ [1])
    ((tLN I t j).card : ℤ) (by decide)
    (fun σ a z ha h => XO_high I t j σ a z ha h) (fun σ z h => XO_reg I t j σ 28 z (by omega) h)
    (fun σ hX _ => by
      obtain ⟨e1, e2⟩ := eCNT_21 I W hW σ j hj hX.1 hX.2.2.2
      refine ⟨e2, ?_⟩
      rw [e1, (hX.2.1.2.1 j hj hS).2]; simp [tLN, hj])
    (hlenB I W hW _ (by simp; omega))
  have p3 : SHT W (.asg 33 (eOFF (.v 21)))
      (fun σ => XO I t j σ ∧ Buf (BB I) (pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)]) σ)
      (fun σ => (XO I t j σ ∧ σ 33 = offN I j) ∧
        Buf (BB I) (pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)]) σ) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hX, hb⟩
    obtain ⟨e1, e2⟩ := eOFF_21 I W hW σ j hj hX.1 hX.2.2.2
    refine ⟨by norm_num, e2, ⟨XO_reg I t j σ 33 _ (by omega) hX, by rw [e1, Function.update_self]⟩,
      Buf_reg (BB I) hB _ σ 33 _ (by norm_num) (by norm_num) hb⟩
  have p4 : SHT W (.asg 34 (eIN (.v 33)))
      (fun σ => (XO I t j σ ∧ σ 33 = offN I j) ∧
        Buf (BB I) (pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)]) σ)
      (fun σ => XO I t j σ ∧ σ 33 = offN I j ∧ σ 34 = szN I j ∧
        Buf (BB I) (pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)]) σ) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨hX, h33⟩, hb⟩
    obtain ⟨e1, e2⟩ := eIN_33 I W hW σ j hj hX.1 h33
    refine ⟨by norm_num, e2, XO_reg I t j σ 34 _ (by omega) hX, ?_, by rw [e1, Function.update_self],
      Buf_reg (BB I) hB _ σ 34 _ (by norm_num) (by norm_num) hb⟩
    rw [Function.update_of_ne (by norm_num)]; exact h33
  have hN : szN I j + 2 < 2 ^ W := by
    have := hval_of I W hW (szN I j + 2) (by omega); rw [Int.natAbs_natCast] at this; exact this
  have p5 := SHT.forL (W := W) (i := 23) (hi := .v 34) (body := EBODY)
    (P := fun σ => XO I t j σ ∧ σ 33 = offN I j ∧ σ 34 = szN I j ∧
        Buf (BB I) (pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)]) σ)
    (szN I j) (EI I t j) (by norm_num) (by decide) hN
    (fun σ ⟨hX, h33, h34, hb⟩ => by
      refine ⟨XO_reg I t j σ 23 0 (by omega) hX, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h33
      · rw [Function.update_of_ne (by norm_num)]; exact h34
      · have : pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j 0 =
            pref I t j ++ [1] ++ [((tLN I t j).card : ℤ)] := by simp [EL]
        rw [this]; exact Buf_reg (BB I) hB _ σ 23 0 (by norm_num) (by norm_num) hb)
    (fun k σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.2.2.1]⟩)
    (fun k σ z ⟨hX, h33, h34, hb⟩ => by
      refine ⟨XO_reg I t j σ 23 z (by omega) hX, ?_, ?_, Buf_reg (BB I) hB _ σ 23 z (by norm_num) (by norm_num) hb⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h33
      · rw [Function.update_of_ne (by norm_num)]; exact h34)
    (fun k hk => EBODY_ht I W hW t hsub j hj hS k hk)
  refine SHT.cost_le (SHT.seq p1 (SHT.seq p2 (SHT.seq p3 (SHT.seq p4 (p5.mono (fun _ h => h) ?_ le_rfl))))) ?_
  · rintro σ ⟨⟨hX, _, _, hb⟩, _⟩
    refine ⟨hX, ?_⟩
    have e : pref I t (j + 1) = pref I t j ++ 1 :: ((tLN I t j).card : ℤ) :: EL I t j (szN I j) := by
      rw [pref_succ, EL_full I t j hj (hsub _)]
      simp only [blkN, hj, dif_pos, if_pos hS, encFinset_eq, tLN]
    rw [e]; exact hb
  · have := forCost_mono 1 100 hszL
    simp only [ALc, Ex.size, eCNT]; omega

def OI (t : PropState I.n) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I noBk σ ∧ Rep I t σ ∧ σ 19 = BB I ∧ Buf (BB I) (pref I t j) σ

noncomputable def OBc : ℕ := 50 + forCost (LL I) 1 100

theorem OBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w)
    (j : ℕ) (hj : j < I.n) :
    SHT W OBODY (fun σ => OI I t j σ ∧ σ 21 = j) (fun σ => OI I t (j + 1) σ ∧ σ 21 = j) (OBc I) := by
  have hB := BB_ge I
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have hlp := len_pref I t hsub j hj.le
  refine SHT.cost_le (SHT.ite (T1 := ALc I) (T2 := (Ex.c 0).size + 6) (by decide) (by decide) ?_ ?_ ?_) ?_
  · rintro σ ⟨hO, h21⟩
    exact ⟨(eDEAD_21 I W hW σ j hj hO.1 h21).2, h0W⟩
  · by_cases hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S
    · refine (ALIVE_ht I W hW t hsub j hj hS).mono ?_ ?_ le_rfl
      · rintro σ ⟨⟨⟨hF, hR, h19, hb⟩, h21⟩, _⟩
        exact ⟨⟨hF, hR, h19, h21⟩, hb⟩
      · rintro σ ⟨⟨hF, hR, h19, h21⟩, hb⟩
        exact ⟨⟨hF, hR, h19, hb⟩, h21⟩
    · rintro σ ⟨⟨⟨hF, hR, h19, hb⟩, h21⟩, hd⟩
      exfalso
      rw [(eDEAD_21 I W hW σ j hj hF h21).1, hR.1 j hj, if_neg hS] at hd
      simp [Ex.eval] at hd
  · by_cases hS : (⟨j, hj⟩ : Fin I.n) ∈ t.S
    · rintro σ ⟨⟨⟨hF, hR, h19, hb⟩, h21⟩, hd⟩
      exfalso
      rw [(eDEAD_21 I W hW σ j hj hF h21).1, hR.1 j hj, if_pos hS] at hd
      simp [Ex.eval] at hd
    · have p := PUT_ht W (BB I) (by omega) (XO I t j) (.c 0) (pref I t j) 0 (by decide)
        (fun σ a z ha h => XO_high I t j σ a z ha h) (fun σ z h => XO_reg I t j σ 28 z (by omega) h)
        (fun σ _ _ => ⟨h0W, rfl⟩) (hlenB I W hW _ (by omega))
      refine p.mono ?_ ?_ le_rfl
      · rintro σ ⟨⟨⟨hF, hR, h19, hb⟩, h21⟩, _⟩
        exact ⟨⟨hF, hR, h19, h21⟩, hb⟩
      · rintro σ ⟨⟨hF, hR, h19, h21⟩, hb⟩
        refine ⟨⟨hF, hR, h19, ?_⟩, h21⟩
        rw [pref_succ]; simpa [blkN, hj, hS] using hb
  · simp only [OBc, ALc, Ex.size, eDEAD]; omega

end KColoringFaster.ListBootstrap.Norm


