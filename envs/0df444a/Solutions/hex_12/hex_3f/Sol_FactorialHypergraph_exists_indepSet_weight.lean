-- Prove2me | solution 1 for FactorialHypergraph.exists_indepSet_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:54:56.355149+00:00
-- url     : https://prove2.me/submissions/7857f24b-f156-4f67-a3cc-a2772cffe4df

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Theorems.hex_b9.hex_49.Thm_FactorialHypergraph_exists_proper_coloring

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace FactorialHypergraph
theorem _root_.solution (G : SimpleGraph α) [DecidableRel G.Adj] (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (w : α → ℝ) :
    ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
      ∑ v : α, w v ≤ (D + 1) * ∑ v ∈ s, w v := by
  obtain ⟨c, hc⟩ := exists_proper_coloring G D hdeg
  -- the colour classes partition the vertex set
  have hsum : ∑ j : Fin (D + 1), ∑ v ∈ Finset.univ.filter (fun v => c v = j), w v
      = ∑ v : α, w v := by
    exact Finset.sum_fiberwise Finset.univ c w
  -- one colour class has at least the average weight
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ j : Fin (D + 1),
      ∑ v ∈ Finset.univ.filter (fun v => c v = j), w v < (∑ v : α, w v) / (D + 1) := by
    intro j
    have hj := hcon (Finset.univ.filter (fun v => c v = j))
      (by
        intro x hx y hy hadj
        simp only [Finset.mem_filter] at hx hy
        exact hc x y hadj (hx.2.trans hy.2.symm))
    have hD : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hD]
    linarith [hj]
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (D + 1))) (fun j _ => hlt j)
  rw [hsum] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hD : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  push_cast at this
  rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hD)] at this
  exact lt_irrefl _ this
end FactorialHypergraph
