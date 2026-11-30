-- Prove2me | solution 1 for FoundationsRL.EluderUCB.sorted_width_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:16:07.053272+00:00
-- url     : https://prove2.me/submissions/9aebd401-79a9-4536-849c-93610c43fbfa

import Mathlib
import Definitions.hex_d4.hex_cb.Def_FoundationsRL_EluderUCB_edimRaw
import Definitions.hex_29.hex_dd.Def_FoundationsRL_EluderUCB_width
import Theorems.hex_11.hex_66.Thm_FoundationsRL_EluderUCB_lemma_12

open scoped ENNReal Classical
open FoundationsRL.EluderUCB

theorem width_le_one_SWc {Act : Type*} (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (π : ℕ → Act) (t : ℕ) (p : Act) : width F fstar β π t p ≤ 1 := by
  unfold width
  refine iSup₂_le fun f hf => ?_
  have h1 := (hF f hf.1 p).2
  have h2 := (hF fstar hfstar p).1
  exact_mod_cast (show f p - fstar p ≤ 1 by linarith)

theorem solution {Act : Type*} (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (hβ : 1 ≤ β) (T : ℕ) (π : ℕ → Act)
    (i : ℕ → ℕ) (hi : Set.BijOn i (Finset.Icc 1 T) (Finset.Icc 1 T))
    (hmono : ∀ τ ∈ Finset.Icc 1 T, ∀ τ' ∈ Finset.Icc 1 T, τ ≤ τ' →
      width F fstar (4 * β) π (i τ') (π (i τ')) ≤ width F fstar (4 * β) π (i τ) (π (i τ)))
    (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 T) (α : ℝ) (hα : 0 < α)
    (hw : (α : EReal) < width F fstar (4 * β) π (i τ) (π (i τ))) :
    (τ : ℝ≥0∞) ≤ ∑ t ∈ Finset.Icc 1 T,
        (if (α : EReal) < width F fstar (4 * β) π t (π t) then (1 : ℝ≥0∞) else 0) ∧
      ∑ t ∈ Finset.Icc 1 T,
          (if (α : EReal) < width F fstar (4 * β) π t (π t) then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (4 * β / α ^ 2 + 1) * (edimRaw F fstar α : ℝ≥0∞) ∧
      ENNReal.ofReal (4 * β / α ^ 2 + 1) * (edimRaw F fstar α : ℝ≥0∞) ≤
        ENNReal.ofReal (5 * β / α ^ 2) * (edimRaw F fstar α : ℝ≥0∞) := by
  refine ⟨?_, lemma_12 F fstar hfstar (4 * β) (by linarith) T π α hα, ?_⟩
  · rw [Finset.sum_boole]
    have hsub : (Finset.Icc 1 τ).image i ⊆
        (Finset.Icc 1 T).filter (fun t => (α : EReal) < width F fstar (4 * β) π t (π t)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have hτT := Finset.mem_Icc.1 hτ
      have hk' := Finset.mem_Icc.1 hk
      have hkT : k ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨hk'.1, hk'.2.trans hτT.2⟩
      rw [Finset.mem_filter]
      exact ⟨hi.mapsTo hkT, lt_of_lt_of_le hw (hmono k hkT τ hτ hk'.2)⟩
    have hinj : Set.InjOn i (Finset.Icc 1 τ : Set ℕ) := by
      intro a ha b hb hab
      have hτT := Finset.mem_Icc.1 hτ
      have ha' := Finset.mem_Icc.1 ha
      have hb' := Finset.mem_Icc.1 hb
      exact hi.injOn (Finset.mem_Icc.2 ⟨ha'.1, ha'.2.trans hτT.2⟩)
        (Finset.mem_Icc.2 ⟨hb'.1, hb'.2.trans hτT.2⟩) hab
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
    have : τ ≤ ((Finset.Icc 1 T).filter
        (fun t => (α : EReal) < width F fstar (4 * β) π t (π t))).card := by omega
    exact_mod_cast this
  · have hw1 := lt_of_lt_of_le hw (width_le_one_SWc F hF fstar hfstar (4 * β) π (i τ) (π (i τ)))
    have hα1 : α < 1 := by exact_mod_cast hw1
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 < α ^ 2 := by positivity
    have key : 4 * β / α ^ 2 + 1 ≤ 5 * β / α ^ 2 := by
      rw [div_add_one hpos.ne', div_le_div_iff_of_pos_right hpos]
      linarith
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal key) _
