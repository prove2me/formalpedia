-- Prove2me | Definitions.hex_61.hex_64.Def_KCF_Two_E
-- name    : KCF_Two_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:41.718813+00:00
-- url     : https://prove2.me/theorems/6164af36-b50e-434d-80f3-8b1d3e48ed7b
-- title:
--   Restricting a two-element list
-- statement:
--   A RAM statement `RST d` that restricts the list of the current vertex $v$ to a single colour by setting one deletion flag and the list size. For an instance with all lists of size at most $2$, in a normalized state without empty lists every remaining list equals its input list and has exactly two colours $a<b$; the file proves that `RST 2` turns the representation of $c$ into that of $c$ with $L(v)=\{a\}$ and `RST 1` into that with $L(v)=\{b\}$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_87.hex_b1.Def_KCF_Two_D

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU
open KColoringFaster.ListBootstrap.Two

variable (I : ListInstance) {bk : ℕ → Option ℤ}

theorem two_full (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c) (hNE : ¬ c.HasEmpty)
    (v : Fin I.n) (hvS : v ∈ c.S) : szN I v.val = 2 ∧ c.L v = LN I v.val := by
  have hc2 := two_le_card c (hg.2 hNE) hNE v hvS
  have hI2 := h2 v
  have hle := Finset.card_le_card (hg.1 v)
  have e : c.L v = I.L v := Finset.eq_of_subset_of_card_le (hg.1 v) (by omega)
  have hLN : LN I v.val = I.L v := by rw [LN_val I v.val v.isLt]
  refine ⟨?_, by rw [e, hLN]⟩
  unfold szN; rw [hLN]; omega

theorem dels_zero (c : PropState I.n) (σ : ℕ → ℤ) (hR : Rep I c σ) (v : Fin I.n) (hvS : v ∈ c.S)
    (hL : c.L v = LN I v.val) : ∀ k, k < szN I v.val → σ (DA I v.val k) = 0 := by
  intro k hk
  by_contra hne
  have h1 := colN_not_mem_curSet I σ v.val k hk hne
  have h2 : colN I v.val k ∈ LN I v.val := by
    rw [← image_colN]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
  rw [← hL, (hR.2.1 v.val v.isLt hvS).1] at h2
  exact h1 h2

theorem min'_LN (v : ℕ) (hsz : szN I v = 2) (h : (LN I v).Nonempty) : (LN I v).min' h = colN I v 0 := by
  rw [Finset.min'_eq_sorted_zero]; unfold colN
  rw [List.getD_eq_getElem]

theorem max'_LN (v : ℕ) (hsz : szN I v = 2) (h : (LN I v).Nonempty) : (LN I v).max' h = colN I v 1 := by
  have hl : ((LN I v).sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort]; exact hsz
  rw [Finset.max'_eq_sorted_last]; unfold colN
  rw [List.getD_eq_getElem _ _ (by omega)]
  congr 1; omega

theorem erase_LN (v : ℕ) (hsz : szN I v = 2) (kk : ℕ) (hkk : kk < 2) :
    (LN I v).erase (colN I v kk) = {colN I v (1 - kk)} := by
  rw [← image_colN, hsz]
  ext x
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, a, ha, rfl⟩
    have : a ≠ kk := fun e => hne (e ▸ rfl)
    congr 1; omega
  · rintro rfl
    refine ⟨fun e => ?_, 1 - kk, by omega, rfl⟩
    have := colN_inj I v _ _ (by omega) (by omega) e; omega

theorem Rep_restrict (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c) (hNE : ¬ c.HasEmpty)
    (v : Fin I.n) (hvS : v ∈ c.S) (kk : ℕ) (hkk : kk < 2) (σ : ℕ → ℤ) (hR : Rep I c σ) :
    Rep I (restrict I c v (colN I v.val (1 - kk)))
      (Function.update (Function.update σ (DA I v.val kk) 1) (EE I + I.n + I.n + v.val) 1) := by
  obtain ⟨hsz, hL⟩ := two_full I h2 c hg hNE v hvS
  have hz := dels_zero I c σ hR v hvS hL
  have hvn := v.isLt
  have hDA := DA_lt I v.val kk hvn (by omega)
  obtain ⟨hd, hl, h5, hb⟩ := hR
  have hS : (restrict I c v (colN I v.val (1 - kk))).S = c.S := rfl
  refine ⟨fun w hw => ?_, fun w hw hwS => ?_, ?_, fun w hw k hk => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hS]; exact hd w hw
  · rw [hS] at hwS
    by_cases hwv : w = v.val
    · subst hwv
      have ev : (⟨v.val, hw⟩ : Fin I.n) = v := rfl
      simp only [ev, restrict, Function.update_self]
      rw [curSet_upd I _ _ _ _ (fun k hk => by have := DA_ge I v.val k; omega),
        curSet_del I σ v.val kk (by omega) (hz kk (by omega)) 1 one_ne_zero, ← (hl _ hvn hvS).1, hL,
        erase_LN I v.val hsz kk hkk]
      simp
    · have hne : (⟨w, hw⟩ : Fin I.n) ≠ v := fun e => hwv (by rw [← e])
      simp only [restrict, Function.update_of_ne hne]
      rw [curSet_upd I _ _ _ _ (fun k hk => by have := DA_ge I w k; omega),
        curSet_upd I _ _ _ _ (fun k hk h => hwv (DA_inj I v.val w kk k hvn hw (by omega) hk h).1.symm),
        Function.update_of_ne (by omega), Function.update_of_ne (by have := DA_ge I v.val kk; omega)]
      exact hl w hw hwS
  · rw [Function.update_of_ne (by unfold EE iB inBase; omega),
      Function.update_of_ne (by unfold DA EE iB inBase; omega), h5]
    have hE : ¬ (restrict I c v (colN I v.val (1 - kk))).HasEmpty := by
      rintro ⟨w, hw, he⟩
      by_cases hwv : w = v
      · subst hwv; simp [restrict] at he
      · simp only [restrict, Function.update_of_ne hwv] at he; exact hNE ⟨w, hw, he⟩
    rw [if_neg hNE, if_neg hE]
  · have hDw := DA_lt I w k hw hk
    have e : EE I + I.n + I.n + I.n + (offN I w + 1 + k) = DA I w k := rfl
    rw [e, Function.update_of_ne (by omega)]
    by_cases h : DA I w k = DA I v.val kk
    · rw [h, Function.update_self]; right; rfl
    · rw [Function.update_of_ne h]; exact hb w hw k hk

theorem RST_ht (W : ℕ) (hW : Bg I < 2 ^ W) (h2 : MaxListLE 2 I) (c : PropState I.n) (hg : Good2 I c)
    (hNE : ¬ c.HasEmpty) (v : Fin I.n) (hvS : v ∈ c.S) (kk : ℕ) (hkk : kk < 2) (d : ℤ)
    (hd : d = (kk : ℤ) + 1) :
    SHT W (RST d) (fun σ => Frame I bk σ ∧ Rep I c σ ∧ σ 21 = v.val)
      (fun σ => Frame I bk σ ∧ Rep I (restrict I c v (colN I v.val (1 - kk))) σ) 30 := by
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hvn := v.isLt
  have hsz := (two_full I h2 c hg hNE v hvS).1
  have hDA := DA_lt I v.val kk hvn (by omega)
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by have := hv 1 (by omega); simpa using this
  let R : (ℕ → ℤ) → Prop := fun σ => ∃ σ0, (Frame I bk σ0 ∧ Rep I c σ0 ∧ σ0 21 = v.val) ∧
    σ = Function.update σ0 (DA I v.val kk) 1
  have s1 : SHT W (.wr (.add (.add (.v 32) (eOFF (.v 21))) (.c d)) (.c 1))
      (fun σ => Frame I bk σ ∧ Rep I c σ ∧ σ 21 = v.val) R (8 + 1 + 1) := by
    apply SHT.wr (by simp [Ex.depth, eOFF]) (by decide)
    rintro σ hP
    obtain ⟨hF, hR, h21⟩ := hP
    have ho := eval_arr I W hW σ 18 21 v.val (EE I) (by norm_num) (by norm_num) hF.1.2.2.1 h21
      (by omega) (by omega)
    rw [hF.2.1 v.val hvn] at ho
    have e0 : (eOFF (.v 21)).eval σ = (offN I v.val : ℤ) := ho.1
    have f32 := hF.1.2.2.2.2.2.2.1
    have e1 : (Ex.add (.v 32) (eOFF (.v 21))).eval σ = ((EE I + I.n + I.n + I.n + offN I v.val : ℕ) : ℤ) := by
      simp only [Ex.eval] at e0 ⊢; rw [e0, f32]; push_cast; ring
    have e2 : (Ex.add (.add (.v 32) (eOFF (.v 21))) (.c d)).eval σ = ((DA I v.val kk : ℕ) : ℤ) := by
      simp only [Ex.eval]; rw [e0, f32, hd]; unfold DA; push_cast; ring
    have hoff := entry_lt I v.val kk hvn (by omega)
    refine ⟨⟨⟨by simp [Ex.ok], ho.2, ?_⟩, ?_, ?_⟩, h1W, ?_, ?_⟩
    · have e1' : Ex.eval σ (Ex.v 32) + Ex.eval σ (eOFF (Ex.v 21)) =
          ((EE I + I.n + I.n + I.n + offN I v.val : ℕ) : ℤ) := e1
      rw [e1']; exact hv _ (by omega)
    · show d.natAbs < 2 ^ W
      rw [hd, show (kk : ℤ) + 1 = ((kk + 1 : ℕ) : ℤ) by push_cast; ring]; exact hv _ (by omega)
    · have e2' : Ex.eval σ ((Ex.v 32).add (eOFF (Ex.v 21))) + Ex.eval σ (Ex.c d) =
          ((DA I v.val kk : ℕ) : ℤ) := e2
      rw [e2']; exact hv _ (by unfold DA at hDA ⊢; omega)
    · rw [e2]; exact_mod_cast (show 16 ≤ DA I v.val kk by omega)
    · rw [e2, Int.toNat_natCast]; exact ⟨σ, ⟨hF, hR, h21⟩, rfl⟩
  have s2 : SHT W (.wr (.add (.v 31) (.v 21)) (.c 1)) R
      (fun σ => Frame I bk σ ∧ Rep I (restrict I c v (colN I v.val (1 - kk))) σ) (3 + 1 + 1) := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨σ0, ⟨hF, hR, h21⟩, rfl⟩
    have f31 := hF.1.2.2.2.2.2.1
    have e : (Ex.add (.v 31) (.v 21)).eval (Function.update σ0 (DA I v.val kk) 1) =
        ((EE I + I.n + I.n + v.val : ℕ) : ℤ) := by
      simp only [Ex.eval]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), f31, h21]; push_cast; ring
    refine ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, h1W, ?_, ?_⟩
    · have e' : Ex.eval (Function.update σ0 (DA I v.val kk) 1) (Ex.v 31) +
          Ex.eval (Function.update σ0 (DA I v.val kk) 1) (Ex.v 21) = ((EE I + I.n + I.n + v.val : ℕ) : ℤ) := e
      rw [e']; exact hv _ (by omega)
    · rw [e]; exact_mod_cast (show 16 ≤ EE I + I.n + I.n + v.val by omega)
    · rw [e, Int.toNat_natCast]
      have hF1 := Frame_upd I σ0 (DA I v.val kk) 1 hF (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by unfold BB; omega))
      refine ⟨Frame_upd I _ _ 1 hF1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inr (by omega)) (Or.inl (by unfold BB; omega)), ?_⟩
      exact Rep_restrict I h2 c hg hNE v hvS kk hkk σ0 hR
  exact SHT.cost_le (SHT.seq s1 s2) (by norm_num)

end KColoringFaster.ListBootstrap.Norm


