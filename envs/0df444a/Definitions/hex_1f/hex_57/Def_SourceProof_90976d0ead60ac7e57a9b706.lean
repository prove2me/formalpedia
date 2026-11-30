-- Prove2me | Definitions.hex_1f.hex_57.Def_SourceProof_90976d0ead60ac7e57a9b706
-- name    : SourceProof_90976d0ead60ac7e57a9b706
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T18:00:57.890054+00:00
-- url     : https://prove2.me/theorems/1f577b02-9eee-4015-9be8-747905dc4df9
-- title:
--   StochLean source theorem: uniformCauchySeqOn_of_eventually_geometric
-- statement:
--   For a sequence of functions into a complete metric space, if successive values differ uniformly on a set by at most $2^{-n}$ for all sufficiently large $n$, the sequence is uniformly Cauchy on that set.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/ForMathlib/Topology/UniformCauchy.lean#L23-L51

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.UniformConvergence

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Uniform Cauchy control from eventually geometric increments

Mathlib's complete extended-metric uniform function space supplies the Cauchy
argument. No boundedness of the functions or of their initial differences is needed.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal UniformConvergence

theorem _root_.Prove2MeSourceProof.h_90976d0ead60ac7e57a9b706 {α E : Type*}
    [MetricSpace E] [CompleteSpace E] {F : ℕ → α → E} {s : Set α}
    (h : ∀ᶠ n in atTop, ∀ x ∈ s,
      edist (F n x) (F (n + 1) x) ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    UniformCauchySeqOn F atTop s := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let G : ℕ → s →ᵤ E := fun n ↦ UniformFun.ofFun (fun x ↦ F n x)
  have hc : CauchySeq (fun n ↦ G (n + N)) := by
    apply cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top
    intro n
    apply UniformFun.edist_le.mpr
    intro x
    change edist (F (n + N) x) (F (n + 1 + N) x) ≤ 1 / 2 ^ n
    rw [show n + 1 + N = (n + N) + 1 by omega]
    calc
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + N) := hN (n + N) (Nat.le_add_left _ _) x x.property
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [pow_add]
        exact mul_le_of_le_one_right'
          (show (2⁻¹ : ℝ≥0∞) ^ N ≤ 1 from pow_le_one₀ (by positivity) (by norm_num))
      _ = 1 / 2 ^ n := by simp [div_eq_mul_inv, ENNReal.inv_pow]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have hfull : Tendsto G atTop (𝓝 g) := (tendsto_add_atTop_iff_nat N).mp hg
  have hu := UniformFun.tendsto_iff_tendstoUniformly.mp hfull
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.uniformCauchySeqOn_iff.mp
    hu.tendstoUniformlyOn.uniformCauchySeqOn ε hε
  exact ⟨K, fun m hm n hn x hx ↦ hK m hm n hn ⟨x, hx⟩ (Set.mem_univ _)⟩


