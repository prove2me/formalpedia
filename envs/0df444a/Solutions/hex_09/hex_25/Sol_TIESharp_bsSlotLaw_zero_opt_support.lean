-- Prove2me | solution 1 for TIESharp.bsSlotLaw_zero_opt_support
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T03:10:14.494275+00:00
-- url     : https://prove2.me/submissions/0a3443fe-f1be-4949-8b14-143b9b992be3

import Mathlib
import Definitions.hex_5c.hex_c5.Def_TIESharp_Nonneg
import Definitions.hex_bd.hex_29.Def_TIESharp_opt
import Definitions.hex_bf.hex_40.Def_TIESharp_IsBSSlotLaw

set_option autoImplicit false

theorem solution (n m : ℕ) (hn : 2 ≤ n)
    (t : Fin n → Fin m → ℝ) (ht : TIESharp.Nonneg t)
    (y : (Fin m → Fin n) → ℝ) (hy : TIESharp.IsBSSlotLaw t y)
    (hopt : TIESharp.opt t = 0) (A : Fin m → Fin n) (hA : 0 < y A) :
    MatousekLP.Scheduling.makespan (Matrix.of t) A = 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  -- an optimal assignment `A₀` with makespan `0`
  obtain ⟨A₀, hA₀⟩ := exists_eq_ciInf_of_finite
    (f := fun B : Fin m → Fin n => MatousekLP.Scheduling.makespan (Matrix.of t) B)
  have hA₀' : MatousekLP.Scheduling.makespan (Matrix.of t) A₀ = 0 := by
    rw [hA₀]; exact hopt
  -- every job has a zero-cost machine
  have hzero : ∀ j, t (A₀ j) j = 0 := by
    intro j
    have h1 : t (A₀ j) j ≤ MatousekLP.Scheduling.load (Matrix.of t) A₀ (A₀ j) := by
      unfold MatousekLP.Scheduling.load
      have := Finset.single_le_sum (f := fun j' => Matrix.of t (A₀ j) j')
        (s := Finset.univ.filter (fun j' => A₀ j' = A₀ j))
        (fun j' _ => ht _ _) (a := j) (by simp)
      simpa using this
    have h2 : MatousekLP.Scheduling.load (Matrix.of t) A₀ (A₀ j) ≤
        MatousekLP.Scheduling.makespan (Matrix.of t) A₀ :=
      le_ciSup (Set.finite_range _).bddAbove (A₀ j)
    exact le_antisymm (by linarith) (ht _ _)
  have hmin : ∀ j, (⨅ k, t k j) = 0 := by
    intro j
    apply le_antisymm
    · exact (ciInf_le (Set.finite_range _).bddBelow (A₀ j)).trans_eq (hzero j)
    · exact le_ciInf fun k => ht k j
  -- jobs sent by `A` to a machine cost nothing there
  have hcost : ∀ j, t (A j) j = 0 := by
    intro j
    obtain ⟨σ, h1, -, -⟩ := hy.2.2.2 A hA (A j)
    have hov := h1 j rfl
    have hq : 0 < TIESharp.bsProb t (A j) j := by
      unfold TIESharp.overlap at hov
      split_ifs at hov with hq
      · exact hq
      · exact absurd hov (lt_irrefl 0)
    unfold TIESharp.bsProb TIESharp.bsCol at hq
    rw [if_pos (hmin j)] at hq
    by_contra hne
    rw [if_neg hne, zero_div] at hq
    exact lt_irrefl 0 hq
  have hload : ∀ i, MatousekLP.Scheduling.load (Matrix.of t) A i = 0 := by
    intro i
    unfold MatousekLP.Scheduling.load
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : A j = i := (Finset.mem_filter.mp hj).2
    subst hj'
    simpa using hcost j
  unfold MatousekLP.Scheduling.makespan
  simp only [hload, ciSup_const]
