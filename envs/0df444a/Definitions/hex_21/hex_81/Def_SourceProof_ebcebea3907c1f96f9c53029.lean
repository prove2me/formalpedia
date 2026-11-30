-- Prove2me | Definitions.hex_21.hex_81.Def_SourceProof_ebcebea3907c1f96f9c53029
-- name    : SourceProof_ebcebea3907c1f96f9c53029
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:17:14.950188+00:00
-- url     : https://prove2.me/theorems/21819cc4-980e-4528-b64b-2ed9d4f05cf2
-- title:
--   Source proof: is Capacitable of mem countable Inf Closure countable Sup Closure
-- statement:
--   This module preserves the source proof of is Capacitable of mem countable Inf Closure countable Sup Closure in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L128-L180

import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_57.hex_e7.Def_SourceProof_064801c839953db404bab0e4
import Definitions.hex_76.hex_9b.Def_SourceProof_084570060323d72008c0a2cf
import Definitions.hex_32.hex_fd.Def_SourceProof_7ff606306e5df9345061442c
import Definitions.hex_28.hex_49.Def_SourceProof_a2d3d028c0735deb217c3bca

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Choquet capacities and the capacitability theorem

A capacity for a paving `p` is a monotone set function `m : Set 𝓧 → ℝ≥0∞` that is continuous along
increasing sequences of sets, and along decreasing sequences of sets of `p`. A set `s` is
capacitable if `m s` is the supremum of `m t` over the sets `t ⊆ s` that are countable intersections
of sets of `p`.

## Main definitions

* `MeasureTheory.Capacity p`: capacities for the paving `p`.
* `MeasureTheory.Measure.capacity`: the capacity defined by a finite measure.
* `MeasureTheory.Capacity.compFst`: the composition of a capacity with the projection `Prod.fst`.
* `MeasureTheory.IsCapacitable m s`: the set `s` is capacitable for the capacity `m`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.isCapacitable`: **Choquet's capacitability theorem**. If the
  paving `p` contains `∅` and is closed under binary unions and intersections, then every analytic
  set for `p` is capacitable for every capacity for `p`.
* `MeasureTheory.IsPavingAnalytic.nullMeasurableSet`: a set that is analytic for the paving of
  measurable sets is null-measurable for every s-finite measure.
* `MeasurableSet.nullMeasurableSet_fst`: **measurable projection theorem**. The projection of a
  measurable set of `𝓧 × 𝓨`, with `𝓨` a standard Borel space, is null-measurable for every
  s-finite measure on `𝓧`.

## References

* [K. Bichteler, *Stochastic integration with jumps*][bichteler2002stochastic]
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

variable {𝓧 𝓚 : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)}
  {s t : Set 𝓧} {f : ℕ → Set 𝓧}

namespace MeasureTheory

variable {m : Capacity p}

namespace Capacity

end Capacity


theorem _root_.Prove2MeSourceProof.h_ebcebea3907c1f96f9c53029 (m : Capacity p)
    (hp_inter : InfClosed p) (hp_union : SupClosed p)
    (hs : s ∈ countableInfClosure (countableSupClosure p)) :
    IsCapacitable m s := by
  rw [mem_countableInfClosure_iff_iInf] at hs
  obtain ⟨A, hA, hs_eq⟩ := hs
  simp_rw [(_root_.Prove2MeSourceProof.h_a2d3d028c0735deb217c3bca (hS := hp_union))] at hA
  choose A hpA hA_mono h_eq using hA
  simp_rw [← h_eq, Set.iSup_eq_iUnion] at hs_eq
  have hs_sub (n : ℕ) : s ⊆ ⋃ j, A n j := by
    rw [← hs_eq]
    exact iInf_le (fun n ↦ ⋃ j, A n j) n
  intro a ha
  -- if `t ⊆ s` and `a < m t`, then `a < m (t ∩ A n j)` for some `j`, by continuity from below
  have step (n : ℕ) (t : Set 𝓧) (ht : t ⊆ s) (hat : a < m t) : ∃ j, a < m (t ∩ A n j) := by
    rw [← Set.inter_eq_left.mpr (ht.trans (hs_sub n)), Set.inter_iUnion,
      _root_.Prove2MeSourceProof.h_7ff606306e5df9345061442c (f := fun j ↦ t ∩ A n j)
        fun i j hij ↦ Set.inter_subset_inter_right _ (hA_mono n hij)] at hat
    exact lt_iSup_iff.mp hat
  choose! k hk using step
  -- define recursively `D 0 = s` and `D (n + 1) = D n ∩ A n (k n (D n))`
  let D : ℕ → Set 𝓧 := fun n ↦ Nat.rec s (fun n D ↦ D ∩ A n (k n D)) n
  have hD_succ (n : ℕ) : D (n + 1) = D n ∩ A n (k n (D n)) := rfl
  have hD (n : ℕ) : D n ⊆ s ∧ a < m (D n) := by
    induction n with
    | zero => exact ⟨subset_rfl, ha⟩
    | succ n ih => exact ⟨hD_succ n ▸ Set.inter_subset_left.trans ih.1, hk n (D n) ih.1 ih.2⟩
  -- the set `⋂ n, B n` is in `countableInfClosure p`, is a subset of `s`, and `a ≤ m (⋂ n, B n)`
  let B n := Set.dissipate (fun i ↦ A i (k i (D i))) n
  have hDB (n : ℕ) : D (n + 1) ⊆ B n := by
    induction n with
    | zero =>
      simp only [B, Set.dissipate_zero_nat, hD_succ]
      exact Set.inter_subset_right
    | succ n ih =>
      simp only [B, Set.dissipate_succ, hD_succ (n + 1)]
      exact Set.inter_subset_inter ih subset_rfl
  have hB_mem n : B n ∈ p := by
    induction n with
    | zero => simp [B, hpA]
    | succ n hn =>
      simp only [B, Set.dissipate_succ]
      exact hp_inter hn (hpA _ _)
  refine ⟨⋂ n, B n, ?_, ?_, ?_⟩
  · rw [mem_countableInfClosure_iff_iInf]
    exact ⟨B, hB_mem, rfl⟩
  · rw [← hs_eq, Set.iInf_eq_iInter]
    gcongr with n
    exact (Set.dissipate_subset le_rfl).trans (Set.subset_iUnion (A n) _)
  · rw [_root_.Prove2MeSourceProof.h_084570060323d72008c0a2cf Set.antitone_dissipate hB_mem]
    exact le_iInf fun n ↦ (hD (n + 1)).2.le.trans ((_root_.Prove2MeSourceProof.h_064801c839953db404bab0e4 (m := m)) (hDB n))
end MeasureTheory


