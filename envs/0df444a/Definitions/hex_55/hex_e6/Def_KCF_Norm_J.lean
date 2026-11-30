-- Prove2me | Definitions.hex_55.hex_e6.Def_KCF_Norm_J
-- name    : KCF_Norm_J
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:07.425362+00:00
-- url     : https://prove2.me/theorems/55e61fd5-dcf7-56db-a2e2-c8fed055b4bd
-- title:
--   Normalization program: output buffer primitive
-- statement:
--   An output buffer with a write pointer, and the rule for appending one computed value to it; the representation invariant is unaffected by writes above the buffer base.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_b8.hex_79.Def_KCF_Norm_I

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

def PUT (e : Ex) : St := .seq (.wr (.v 28) e) (.asg 28 (.add (.v 28) (.c 1)))

def Buf (B : ℕ) (l : List ℤ) (σ : ℕ → ℤ) : Prop :=
  σ 28 = B + 1 + l.length ∧ ∀ i, i < l.length → σ (B + 1 + i) = l.getD i 0

theorem PUT_ht (W B : ℕ) (hB : 28 ≤ B) (X : (ℕ → ℤ) → Prop) (e : Ex) (l : List ℤ) (x : ℤ)
    (hd : e.depth ≤ 15)
    (hXm : ∀ σ a z, B + 1 ≤ a → X σ → X (Function.update σ a z))
    (hX28 : ∀ σ z, X σ → X (Function.update σ 28 z))
    (hok : ∀ σ, X σ → Buf B l σ → e.ok W σ ∧ e.eval σ = x)
    (hlen : B + 1 + l.length + 2 < 2 ^ W) :
    SHT W (PUT e) (fun σ => X σ ∧ Buf B l σ) (fun σ => X σ ∧ Buf B (l ++ [x]) σ) (e.size + 6) := by
  have a1 : SHT W (.wr (.v 28) e) (fun σ => X σ ∧ Buf B l σ)
      (fun σ => X σ ∧ (∀ i, i < (l ++ [x]).length → σ (B + 1 + i) = (l ++ [x]).getD i 0) ∧
        σ 28 = B + 1 + l.length) (1 + e.size + 1) := by
    apply SHT.wr (by decide) hd
    rintro σ ⟨hX, h28, hb⟩
    obtain ⟨hok, hev⟩ := hok σ hX ⟨h28, hb⟩
    refine ⟨by simp [Ex.ok], hok, ?_, ?_⟩
    · simp only [Ex.eval, h28]; push_cast; omega
    · simp only [Ex.eval, h28, hev]
      rw [show ((B : ℤ) + 1 + l.length).toNat = B + 1 + l.length by omega]
      refine ⟨hXm _ _ _ (by omega) hX, fun i hi => ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i l.length with h | h
        · rw [Function.update_of_ne (by omega), hb i h, List.getD_append _ _ _ _ h]
        · have : i = l.length := by omega
          subst this; rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by omega)]; exact h28
  unfold PUT
  refine SHT.cost_le (SHT.seq (T2 := (Ex.add (.v 28) (.c 1)).size + 1) a1 ?_) ?_
  · apply SHT.asg (by decide)
    rintro σ ⟨hX, hb, h28⟩
    refine ⟨by norm_num, ⟨by simp [Ex.ok], ?_, ?_⟩, hX28 _ _ hX, ?_, fun i hi => ?_⟩
    · change 1 < 2 ^ W; omega
    · simp only [Ex.eval, h28]; push_cast
      rw [show ((B : ℤ) + 1 + l.length + 1) = ((B + 1 + l.length + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]; omega
    · simp only [Function.update_self, Ex.eval, h28, List.length_append, List.length_singleton]
      push_cast; ring
    · rw [Function.update_of_ne (by omega)]; exact hb i hi
  · simp only [Ex.size]; omega

variable (I : ListInstance)

theorem Rep_upd_high (t : PropState I.n) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ)
    (ha : EE I + I.n + I.n + I.n + LL I ≤ a) (h : Rep I t σ) : Rep I t (Function.update σ a z) := by
  obtain ⟨hd, hl, h5, hb⟩ := h
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨fun w hw => ?_, fun w hw hS => ?_, ?_, fun w hw k hk => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hd w hw
  · rw [curSet_upd I σ w a z (fun k hk => by have := DA_lt I w k hw hk; omega),
      Function.update_of_ne (by omega)]; exact hl w hw hS
  · rw [Function.update_of_ne (by omega)]; exact h5
  · have := DA_lt I w k hw hk
    unfold DA at this
    rw [Function.update_of_ne (by omega)]; exact hb w hw k hk

theorem FR_high (t : PropState I.n) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : BB I + 1 ≤ a)
    (hF : Frame I noBk σ) (hR : Rep I t σ) :
    Frame I noBk (Function.update σ a z) ∧ Rep I t (Function.update σ a z) := by
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  unfold BB at ha
  exact ⟨Frame_upd I σ a z hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (fun _ => rfl)), Rep_upd_high I t σ a z (by omega) hR⟩

end KColoringFaster.ListBootstrap.Norm


