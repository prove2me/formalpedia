-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.binary_search_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:17:49.20114+00:00
-- url     : https://prove2.me/submissions/026388f3-ba37-4e0d-99d3-2670e92e4c99

import Mathlib
import Theorems.hex_68.hex_5a.Thm_DirectedGlobalMincut_Sampling_binary_search_guess
import Theorems.hex_b8.hex_b2.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ j : ℕ, Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ j) ∧
      ¬ Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ (j + 1)) ∧
      ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
        (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
        (∀ T, IsTree G r T → ∀ e, ∑ T', ((κ T) T').toReal * incidence T' e ≤
          (incidence T e + w e / (5 / 4 : ℝ) ^ j) / 2) ∧
        ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e = lam →
          1 / 2 < ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
            (if OneRespects G T S then 1 else 0) := by
  obtain ⟨-, j, hdom, hndom, hLle, hlt⟩ := binary_search_guess G r w hw lam hlam hcut hmin
  obtain ⟨κ, hκT, hκE⟩ := marginal_contraction_kernel G r _ hdom
  refine ⟨j, hdom, hndom, κ, hκT, hκE, fun S hS hSeq => ?_⟩
  have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ j := by positivity
  have hq : ∑ e ∈ G.enteringArcs S, w e / (5 / 4 : ℝ) ^ j < 4 / 3 := by
    rw [← Finset.sum_div, hSeq, div_lt_iff₀ hpos]
    linarith
  exact (iterated_marginal_contraction G r _ κ hκT hκE T₀ hT₀ t).2.2 S hS hq ht
