-- Prove2me | solution 1 for QMaxCutSDP.Rounding.eq_21_24
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:21:42.391778+00:00
-- url     : https://prove2.me/submissions/98abc0ea-3bc9-49bf-9322-1c1004f9eb35

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model
import Theorems.hex_e0.hex_13.Thm_QMaxCutSDP_Rounding_lemma_4
import Theorems.hex_42.hex_75.Thm_QMaxCutSDP_Rounding_eq_19

open Matrix MeasureTheory

namespace QMaxCutSDPPortEq21

open QMaxCutSDP.Rounding

private lemma cos_two_thetaE {n N : ℕ} (v : SDPVec n N) (i k : Fin n) :
    Real.cos (2 * thetaE v i k) = Real.exp (-alpha0 * max (gammaE v i k) 0) := by
  unfold thetaE
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlo : -1 ≤ Real.exp (-alpha0 * max (gammaE v i k) 0) := by
    linarith [Real.exp_pos (-alpha0 * max (gammaE v i k) 0)]
  have hhi : Real.exp (-alpha0 * max (gammaE v i k) 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ha : 0 ≤ alpha0 := by norm_num [alpha0]
    have hm : 0 ≤ max (gammaE v i k) 0 := le_max_right _ _
    nlinarith
  exact Real.cos_arccos hlo hhi

private lemma gammaE_symm {n N : ℕ} (v : SDPVec n N) (hv : IsSFeasible v)
    {i j : Fin n} (hij : i ≠ j) :
    gammaE v i j = gammaE v j i := by
  have hve : vEdge v i j = vEdge v j i := by
    unfold vEdge
    refine Finset.sum_congr rfl fun a _ => hv.2.2.2.2.2.2.2.2 i j a hij
  unfold gammaE
  rw [hve]

private lemma sum_positiveNeighbors_le_one {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : SDPVec n N) (hv : IsSFeasible v) (i : Fin n) :
    ∑ k ∈ positiveNeighbors G v i, gammaE v i k ≤ 1 := by
  have hmem_adj : ∀ k ∈ positiveNeighbors G v i, G.Adj i k := fun k hk =>
    (G.mem_neighborFinset i k).mp (Finset.mem_filter.mp hk).1
  have hi_not : i ∉ positiveNeighbors G v i := fun hi =>
    G.loopless.irrefl i (hmem_adj i hi)
  have hmono := lemma_4 G v hv i (positiveNeighbors G v i) hi_not hmem_adj
  have hrewrite :
      ∑ k ∈ positiveNeighbors G v i, ((v.v0 - vEdge v i k) ⬝ᵥ v.v0) =
        2 * ((positiveNeighbors G v i).card : ℝ) +
          2 * ∑ k ∈ positiveNeighbors G v i, gammaE v i k := by
    have hterm : ∀ k ∈ positiveNeighbors G v i,
        (v.v0 - vEdge v i k) ⬝ᵥ v.v0 = 2 * (1 + gammaE v i k) :=
      fun k hk => (eq_19 v hv i k (G.ne_of_adj (hmem_adj k hk))).2
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  rw [hrewrite] at hmono
  linarith

private lemma neighborProduct_ge {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : SDPVec n N) (hv : IsSFeasible v) {i j : Fin n} (hadj : G.Adj i j) :
    Real.exp (-alpha0 * (1 - max (gammaE v i j) 0)) ≤ neighborProduct G (thetaE v) i j := by
  unfold neighborProduct
  have hprod :
      ∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * thetaE v i k) =
        ∏ k ∈ (G.neighborFinset i).erase j, Real.exp (-alpha0 * max (gammaE v i k) 0) :=
    Finset.prod_congr rfl fun k _ => cos_two_thetaE v i k
  rw [hprod, ← Real.exp_sum, ← Finset.mul_sum]
  have hsum_eq :
      ∑ k ∈ (G.neighborFinset i).erase j, max (gammaE v i k) 0 =
        ∑ k ∈ (positiveNeighbors G v i).erase j, gammaE v i k := by
    have hfilt :
        (positiveNeighbors G v i).erase j =
          ((G.neighborFinset i).erase j).filter (fun k => 0 < gammaE v i k) := by
      ext k
      simp only [positiveNeighbors, Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [hfilt, ← Finset.sum_filter_add_sum_filter_not ((G.neighborFinset i).erase j)
      (fun k => 0 < gammaE v i k)]
    have hzero :
        ∑ k ∈ ((G.neighborFinset i).erase j).filter (fun k => ¬ 0 < gammaE v i k),
          max (gammaE v i k) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      exact max_eq_right (not_lt.mp (Finset.mem_filter.mp hk).2)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact max_eq_left (Finset.mem_filter.mp hk).2.le
  rw [hsum_eq]
  have hsum_le :
      ∑ k ∈ (positiveNeighbors G v i).erase j, gammaE v i k ≤
        1 - max (gammaE v i j) 0 := by
    have hmono := sum_positiveNeighbors_le_one G v hv i
    by_cases hpos : 0 < gammaE v i j
    · have hj_mem : j ∈ positiveNeighbors G v i := by
        simp only [positiveNeighbors, Finset.mem_filter]
        exact ⟨(G.mem_neighborFinset i j).mpr hadj, hpos⟩
      have hsplit := Finset.add_sum_erase (positiveNeighbors G v i)
        (fun k => gammaE v i k) hj_mem
      rw [max_eq_left hpos.le]
      linarith
    · have hj_not : j ∉ positiveNeighbors G v i := by
        simp only [positiveNeighbors, Finset.mem_filter, not_and]
        intro _; exact hpos
      rw [Finset.erase_eq_of_notMem hj_not, max_eq_right (not_lt.mp hpos)]
      linarith
  rw [Real.exp_le_exp]
  have ha : 0 ≤ alpha0 := by norm_num [alpha0]
  nlinarith

end QMaxCutSDPPortEq21

open QMaxCutSDP.Rounding

theorem solution {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : SDPVec n N) (hv : IsSFeasible v) :
    (∀ i : Fin n, ∑ k ∈ positiveNeighbors G v i, gammaE v i k ≤ 1) ∧
    (∀ i j : Fin n, G.Adj i j → 0 ≤ gammaE v i j → gammaE v i j ≤ 1 →
      Real.exp (-alpha0 * (1 - gammaE v i j)) ≤
        neighborProduct G (thetaE v) i j ∧
      Real.exp (-alpha0 * (1 - gammaE v i j)) ≤
        neighborProduct G (thetaE v) j i) := by
  refine ⟨QMaxCutSDPPortEq21.sum_positiveNeighbors_le_one G v hv, ?_⟩
  intro i j hadj h0 _
  have hmax : max (gammaE v i j) 0 = gammaE v i j := max_eq_left h0
  constructor
  · simpa [hmax] using QMaxCutSDPPortEq21.neighborProduct_ge G v hv hadj
  · have hsymm : gammaE v j i = gammaE v i j :=
      QMaxCutSDPPortEq21.gammaE_symm v hv (G.ne_of_adj hadj).symm
    simpa [hsymm, hmax] using QMaxCutSDPPortEq21.neighborProduct_ge G v hv hadj.symm
