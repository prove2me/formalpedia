-- Prove2me | solution 1 for AutobidInapprox.partial_labeling_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:25:51.901636+00:00
-- url     : https://prove2.me/submissions/5d512497-194d-48e8-aa2e-31b26552d143

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover

noncomputable section
open Classical
open AutobidInapprox

theorem solution (L : LabelCover) (δ : ℝ) (hδ : 0 ≤ δ) (hL : L.AtMostSat δ)
    (z₁ : Fin L.a → Fin L.s → Prop) (z₂ : Fin L.b → Fin L.s → Prop)
    (h₁ : ∀ u σ σ', z₁ u σ → z₁ u σ' → σ = σ') (h₂ : ∀ v σ σ', z₂ v σ → z₂ v σ' → σ = σ') :
    ((Finset.univ.filter
      (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ))).card : ℝ) ≤ δ * L.m := by
  rcases Nat.eq_zero_or_pos L.s with hs | hs
  · -- empty alphabet: no edge is counted
    have : (Finset.univ.filter
        (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ))) = ∅ := by
      apply Finset.filter_false_of_mem
      rintro e - ⟨σ, -⟩
      exact absurd σ.2 (by omega)
    rw [this, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg _)
  · let d : Fin L.s := ⟨0, hs⟩
    let ℓ₁ : Fin L.a → Fin L.s := fun u => if h : ∃ σ, z₁ u σ then h.choose else d
    let ℓ₂ : Fin L.b → Fin L.s := fun v => if h : ∃ σ, z₂ v σ then h.choose else d
    have hsub : (Finset.univ.filter
        (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ))) ⊆
        Finset.univ.filter (fun e => L.proj e (ℓ₁ (L.edge e).1) = ℓ₂ (L.edge e).2) := by
      intro e he
      obtain ⟨σ, hz1, hz2⟩ := (Finset.mem_filter.1 he).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have e1 : ∃ σ, z₁ (L.edge e).1 σ := ⟨σ, hz1⟩
      have e2 : ∃ τ, z₂ (L.edge e).2 τ := ⟨_, hz2⟩
      have hl1 : ℓ₁ (L.edge e).1 = σ := by
        simp only [ℓ₁, dif_pos e1]; exact h₁ _ _ _ e1.choose_spec hz1
      have hl2 : ℓ₂ (L.edge e).2 = L.proj e σ := by
        simp only [ℓ₂, dif_pos e2]; exact h₂ _ _ _ e2.choose_spec hz2
      rw [hl1, hl2]
    calc ((Finset.univ.filter
          (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ))).card : ℝ)
        ≤ (L.numSat ℓ₁ ℓ₂ : ℝ) := by
          unfold LabelCover.numSat; exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ * L.m := hL ℓ₁ ℓ₂
