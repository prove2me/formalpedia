-- Prove2me | solution 1 for AutobidInapprox.equilibria_seq_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:23.191606+00:00
-- url     : https://prove2.me/submissions/7f40c34e-117d-4063-b5ab-8cefd121c0c0

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_02.hex_8f.Thm_AutobidInapprox_seq_objectives_rounds
import Theorems.hex_4f.hex_ee.Thm_AutobidInapprox_equilibrium_optima_attained

noncomputable section
open Classical
open AutobidInapprox

/-- An average of `T ≥ 1` numbers in `[a, b]` lies in `[a, b]`. -/
theorem avg_between (T : ℕ) (hT : 1 ≤ T) (f : ℕ → ℝ) (a b : ℝ)
    (hf : ∀ t ∈ Finset.Icc 1 T, a ≤ f t ∧ f t ≤ b) :
    a ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, f t ∧ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, f t ≤ b := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hlo : (T : ℝ) * a ≤ ∑ t ∈ Finset.Icc 1 T, f t := by
    have := Finset.card_nsmul_le_sum (Finset.Icc 1 T) f a (fun t ht => (hf t ht).1)
    rw [nsmul_eq_mul, hcard] at this; exact this
  have hhi : ∑ t ∈ Finset.Icc 1 T, f t ≤ (T : ℝ) * b := by
    have := Finset.sum_le_card_nsmul (Finset.Icc 1 T) f b (fun t ht => (hf t ht).2)
    rw [nsmul_eq_mul, hcard] at this; exact this
  constructor
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hTp]; linarith
  · rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hTp]; linarith

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : ∀ t ∈ Finset.Icc 1 T, I.IsEquilibrium (m t) (x t)) :
    (∃ m₁ x₁ m₂ x₂, I.IsEquilibrium m₁ x₁ ∧ I.IsEquilibrium m₂ x₂ ∧
      I.welfare x₁ ≤ I.seqWelfare T x ∧ I.seqWelfare T x ≤ I.welfare x₂) ∧
    (∃ m₁ x₁ m₂ x₂, I.IsEquilibrium m₁ x₁ ∧ I.IsEquilibrium m₂ x₂ ∧
      I.revenue m₁ x₁ ≤ I.seqRevenue T m x ∧ I.seqRevenue T m x ≤ I.revenue m₂ x₂) := by
  obtain ⟨⟨mr, xr, hr, hrmax⟩, ⟨mr', xr', hr', hrmin⟩, ⟨mw, xw, hw, hwmax⟩, ⟨mw', xw', hw', hwmin⟩⟩ :=
    equilibrium_optima_attained I hV hNR
  obtain ⟨eW, eR⟩ := seq_objectives_rounds I hNR T m x
  refine ⟨⟨mw', xw', mw, xw, hw', hw, ?_⟩, ⟨mr', xr', mr, xr, hr', hr, ?_⟩⟩
  · rw [eW]
    exact avg_between T hT _ _ _ fun t ht =>
      ⟨hwmin _ _ (h t ht), hwmax _ _ (h t ht)⟩
  · rw [eR]
    exact avg_between T hT _ _ _ fun t ht =>
      ⟨hrmin _ _ (h t ht), hrmax _ _ (h t ht)⟩
