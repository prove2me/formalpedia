-- Prove2me | solution 1 for AutobidInapprox.responsive_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:22:13.281847+00:00
-- url     : https://prove2.me/submissions/e065c664-2c32-4ff2-b8b8-7084a3585151

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (α α' β β' μ : ℝ) (hα : α ≤ α') (hβ : β ≤ β') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsResponsive T α β μ m x) : I.IsResponsive T α' β' μ m x := by
  obtain ⟨⟨hT, hA, hR⟩, hsafe, c, hc, hresp⟩ := h
  refine ⟨⟨hT, hA, fun i => by have := hR i; linarith⟩, hsafe, c, hc,
    fun s hs i t₁ ht₁ t₂ ht₂ hwin hratio => hresp s hs i t₁ ht₁ t₂ ht₂ ?_ hratio⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have := mul_le_mul_of_nonneg_right hα hT0
  linarith
