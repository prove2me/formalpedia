-- Prove2me | solution 1 for AutobidInapprox.gadget_welfare_soundness_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:57:13.200948+00:00
-- url     : https://prove2.me/submissions/11491da3-8dfd-465d-bc4b-df66cface343

import Mathlib
import Theorems.hex_8e.hex_69.Thm_AutobidInapprox_welfare_soundness_approx
import Theorems.hex_18.hex_61.Thm_AutobidInapprox_edge_item_welfare_sum_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, (∑ i, x i (edgeItem e) * I.val i (edgeItem e) +
        ∑ i, x i (incItem e) * I.val i (incItem e)) ≤
      (1 + ε) * L.m + δLC * L.m +
        L.m * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
          (1 + ε) / I.M) := by
  have hw := welfare_soundness_approx L δLC hδLC hL I ε ε' β δ edgeB incB c edgeItem incItem hG ℓ₁ ℓ₂
    hε hβ0 hβ hM hM2 hδ hMδ m x h hgap hd₁ hd₂ hu₁ hu₂ hAND
  have he := edge_item_welfare_sum_approx I ε β edgeB incB c edgeItem incItem hG hε hβ m x h
  rw [Fintype.card_fin] at he
  rw [Finset.sum_add_distrib, he]
  linarith
