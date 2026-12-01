-- Prove2me | Definitions.hex_a5.hex_2e.Def_MonotoneMVJump_CE_Cadlag
-- name    : MonotoneMVJump_CE_Cadlag
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:52:31.925656+00:00
-- url     : https://prove2.me/theorems/a52ed2c9-0f01-580e-a4e7-1a7b2ffcb1b9
-- title:
--   Càdlàg algebra and left limits of step functions
-- statement:
--   Sums and products of càdlàg functions on $[0,\infty)$ are càdlàg; continuous functions and the steps $s\mapsto c\,\mathbf 1_{\{a\le s\}}$ are càdlàg; and for a finite sum of steps the left limit at $t>0$ is $\sum_i c_i\mathbf 1_{\{a_i<t\}}$.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_bf.hex_86.Def_KurtzProtter91_Integrals_Skorohod

open Filter Topology
open scoped NNReal ENNReal

namespace MonotoneMVJump.Compare.CE

open KurtzProtter91.Integrals

lemma isCadlag_of_continuous' {x : ℝ≥0 → ℝ} (hx : Continuous x) : IsCadlag x :=
  ⟨fun t => hx.continuousAt.continuousWithinAt,
    fun t _ => ⟨x t, hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

lemma IsCadlag.add' {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) :
    IsCadlag (fun t => x t + y t) :=
  ⟨fun t => (hx.1 t).add (hy.1 t), fun t ht => by
    obtain ⟨a, ha⟩ := hx.2 t ht
    obtain ⟨b, hb⟩ := hy.2 t ht
    exact ⟨a + b, ha.add hb⟩⟩

lemma IsCadlag.mul' {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) :
    IsCadlag (fun t => x t * y t) :=
  ⟨fun t => (hx.1 t).mul (hy.1 t), fun t ht => by
    obtain ⟨a, ha⟩ := hx.2 t ht
    obtain ⟨b, hb⟩ := hy.2 t ht
    exact ⟨a * b, ha.mul hb⟩⟩

lemma isCadlag_const' (c : ℝ) : IsCadlag (fun _ : ℝ≥0 => c) :=
  isCadlag_of_continuous' continuous_const

lemma tendsto_step_left (a : ℝ≥0) (c : ℝ) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => if a ≤ s then c else 0) (𝓝[<] t) (𝓝 (if a < t then c else 0)) := by
  by_cases hat : a < t
  · rw [if_pos hat]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hat)] with s hs
    rw [if_pos (le_of_lt hs)]
  · rw [if_neg hat]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [if_neg (not_le.mpr (lt_of_lt_of_le hs (not_lt.mp hat)))]

lemma isCadlag_step (a : ℝ≥0) (c : ℝ) : IsCadlag (fun s : ℝ≥0 => if a ≤ s then c else 0) := by
  refine ⟨fun t => ?_, fun t _ => ⟨_, tendsto_step_left a c t⟩⟩
  by_cases hat : a ≤ t
  · exact continuousWithinAt_const.congr (fun s hs => if_pos (le_trans hat hs)) (if_pos hat)
  · have h : (fun s : ℝ≥0 => if a ≤ s then c else 0) =ᶠ[𝓝[Set.Ici t] t] fun _ => (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (not_le.mp hat))] with s hs
      exact if_neg (not_le.mpr hs)
    exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : ℝ)) _ t
      ).congr_of_eventuallyEq h (if_neg hat)

lemma isCadlag_finset_sum {ι : Type*} (F : Finset ι) (x : ι → ℝ≥0 → ℝ)
    (h : ∀ i ∈ F, IsCadlag (x i)) : IsCadlag (fun t => ∑ i ∈ F, x i t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isCadlag_const' 0
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact IsCadlag.add' (h i (Finset.mem_insert_self i F))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma tendsto_finset_sum_step_left {ι : Type*} (F : Finset ι) (a : ι → ℝ≥0) (c : ι → ℝ)
    (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => ∑ i ∈ F, if a i ≤ s then c i else 0) (𝓝[<] t)
      (𝓝 (∑ i ∈ F, if a i < t then c i else 0)) :=
  tendsto_finset_sum F fun i _ => tendsto_step_left (a i) (c i) t

lemma leftLim_eq {f : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t) {y : ℝ} (h : Tendsto f (𝓝[<] t) (𝓝 y)) :
    Function.leftLim f t = y := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto h

end MonotoneMVJump.Compare.CE


