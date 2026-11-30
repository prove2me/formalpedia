-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.real_weight_tree_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:41.981151+00:00
-- url     : https://prove2.me/submissions/bcba5681-55cb-4d30-8b20-95457338f7bc

import Mathlib
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
import Theorems.hex_a5.hex_95.Thm_DirectedGlobalMincut_Sampling_direct_tree_sampling

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e ≤ w e / L) ∧
      ∀ S, IsRootedCut r S →
        2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by
  obtain ⟨x, hx, hxw⟩ := edmonds_dominated_point_real G r w hw lam hlam hcut
  obtain ⟨k, c, U, hc0, hc1, hU, hm, hres⟩ := direct_tree_sampling G r x hx
  have hxL : ∀ e, x e ≤ w e / L := fun e =>
    (hxw e).trans (div_le_div_of_nonneg_left (hw e) hL0 hL)
  refine ⟨k, c, U, hc0, hc1, hU, fun e => (hm e).le.trans (hxL e), fun S hS => ?_⟩
  have h1 := hres S hS
  have h2 : ∑ e ∈ G.enteringArcs S, x e ≤ (∑ e ∈ G.enteringArcs S, w e) / L := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum (fun e _ => hxL e)
  linarith
