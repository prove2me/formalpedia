-- Prove2me | solution 1 for FactorialHypergraph.auxiliary_erdos_problem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:35:47.477256+00:00
-- url     : https://prove2.me/submissions/28513c3f-f756-4dfa-b7da-051df3894b5b

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_ad.hex_44.Thm_FactorialHypergraph_main_quantitative
import Theorems.hex_12.hex_60.Thm_FactorialHypergraph_mem_goodSet


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ n : ℕ,
      L.factorial < n ∧
      n ≤ (L + 1).factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ n → L < p) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial := by
  obtain ⟨η, hη, L₁, hL₁⟩ := main_quantitative h
  refine ⟨max L₁ 2, ?_⟩
  intro L hL
  have hL₁' : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
  have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hlogpos : 0 < Real.log L := Real.log_pos (by linarith)
  have hXpos : (0 : ℝ) < ((L + 1).factorial : ℝ) := by
    exact_mod_cast (L + 1).factorial_pos
  have hpos : 0 < ((L + 1).factorial : ℝ) ^ η / (100 * Real.log L) := by
    apply div_pos (Real.rpow_pos_of_pos hXpos _)
    positivity
  have hcard : 0 < ((goodSet L).card : ℝ) := lt_of_lt_of_le hpos (hL₁ L hL₁')
  have hne : (goodSet L).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hcard
  obtain ⟨n, hn⟩ := hne
  rw [mem_goodSet] at hn
  obtain ⟨⟨hn1, hn2⟩, hrough, hdiff⟩ := hn
  refine ⟨n, ?_, hn2, hrough, hdiff⟩
  have : 0 < L.factorial := L.factorial_pos
  omega
end FactorialHypergraph
