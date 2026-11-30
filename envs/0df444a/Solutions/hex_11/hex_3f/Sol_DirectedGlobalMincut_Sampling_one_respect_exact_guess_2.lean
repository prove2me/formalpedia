-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.one_respect_exact_guess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:04:49.835628+00:00
-- url     : https://prove2.me/submissions/6c87f6d6-4e55-4a39-9dcb-783dcb58a6d4

import Mathlib
import Theorems.hex_9e.hex_8c.Thm_DirectedGlobalMincut_Sampling_chain_one_respect_any_cut
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) (hQ : ∑ e ∈ G.enteringArcs S, q e ≤ 1) :
    1 - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by
  have hmain := chain_one_respect_any_cut G r q κ hκT hκE T₀ hT₀ t S hS
  have hC : (((T₀ ∩ G.enteringArcs S).card : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 := (tree_card G r T₀ hT₀).2 S
    have h2 : (((T₀ ∩ G.enteringArcs S).card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub (Fin.pos r), Nat.cast_one] at h2
  have ha0 : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  have ha1 : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have e1 : (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e ≤ 1 - (2 : ℝ)⁻¹ ^ t :=
    by nlinarith
  have e2 : (2 : ℝ)⁻¹ ^ t * (((T₀ ∩ G.enteringArcs S).card : ℕ) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left hC ha0
  linarith
