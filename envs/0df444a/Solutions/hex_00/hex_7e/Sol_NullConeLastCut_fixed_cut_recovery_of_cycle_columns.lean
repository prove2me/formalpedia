-- Prove2me | solution 1 for NullConeLastCut.fixed_cut_recovery_of_cycle_columns
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:10:40.5974+00:00
-- url     : https://prove2.me/submissions/4ef1c319-5bc3-4822-823c-2a9298add2ac

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter
open scoped BigOperators Topology

private theorem squared_norm_of_orthogonal_sum
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Cycle → H) (orthogonal : ∀ c d, c ≠ d → inner ℂ (v c) (v d) = 0)
    (S : Finset Cycle) :
    ‖∑ c ∈ S, v c‖ ^ 2 = ∑ c ∈ S, ‖v c‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hnotmem ih =>
    have cross : inner ℂ (v c) (∑ d ∈ S, v d) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun d hd => orthogonal c d (fun h => hnotmem (h.symm ▸ hd))
    simp only [Finset.sum_insert hnotmem]
    rw [@norm_add_sq ℂ, cross, ih]
    simp

theorem solution
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (Z₁ : ℕ → ℝ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = Z₁ n) :
    (∀ P : Finset Cycle, P.Nonempty →
      Tendsto (fun n => ∑ c ∈ P ∩ kept n, column n c) atTop (𝓝 (∑ c ∈ P, exactColumn c))) ∧
    (∀ (n : ℕ) (P : Finset Cycle), P.Nonempty → ‖∑ c ∈ P ∩ kept n, column n c‖ ^ 2 ≤ Z₁ n) := by
  constructor
  · intro P _
    have hlimit := tendsto_finsetSum P (fun c _ => recovers c)
    refine hlimit.congr' (Eventually.of_forall fun n => ?_)
    have hfilter : P.filter (fun c => c ∈ kept n) = P ∩ kept n := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_inter]
    rw [← Finset.sum_filter, hfilter]
  · intro n P _
    calc
      ‖∑ c ∈ P ∩ kept n, column n c‖ ^ 2 =
          ∑ c ∈ P ∩ kept n, ‖column n c‖ ^ 2 :=
        squared_norm_of_orthogonal_sum (column n) (orthogonal n) (P ∩ kept n)
      _ ≤ ∑ c ∈ kept n, ‖column n c‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => sq_nonneg _)
      _ = Z₁ n := mass n
