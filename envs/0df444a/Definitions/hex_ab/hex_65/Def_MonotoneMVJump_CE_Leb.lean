-- Prove2me | Definitions.hex_ab.hex_65.Def_MonotoneMVJump_CE_Leb
-- name    : MonotoneMVJump_CE_Leb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:51:39.136187+00:00
-- url     : https://prove2.me/theorems/ab652ac3-365d-5f4b-8dc9-37d0ccd1840b
-- title:
--   Lebesgue measure on the nonnegative reals
-- statement:
--   Basic facts about Lebesgue measure $\lambda^+$ on $[0,\infty)$ (the comap of Lebesgue measure under the inclusion $\mathbb R_{\ge0}\hookrightarrow\mathbb R$): $\lambda^+((a,b])=b-a$, $\lambda^+([0,a])=a$, singletons are null, and $\lambda^+$ is σ-finite and finite on compacts.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_b1.hex_de.Def_JacodTodorov10_LLN_Noise

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

lemma emb_coe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  NNReal.isClosedEmbedding_coe.measurableEmbedding

instance : IsFiniteMeasureOnCompacts lebPos := by
  unfold lebPos
  exact .comap' _ NNReal.continuous_coe emb_coe

instance : SigmaFinite lebPos := inferInstance

lemma lebPos_apply (s : Set ℝ≥0) : lebPos s = volume (((↑) : ℝ≥0 → ℝ) '' s) := by
  unfold lebPos; exact emb_coe.comap_apply _ _

lemma lebPos_Ioc (a b : ℝ≥0) : lebPos (Set.Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  rw [lebPos_apply]
  have : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc a b = Set.Ioc (a : ℝ) b := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · intro hx
      have hx0 : 0 ≤ x := le_trans a.2 hx.1.le
      refine ⟨⟨x, hx0⟩, ⟨?_, ?_⟩, rfl⟩
      · exact_mod_cast hx.1
      · exact_mod_cast hx.2
  rw [this, Real.volume_Ioc]

lemma lebPos_singleton (a : ℝ≥0) : lebPos {a} = 0 := by
  rw [lebPos_apply, Set.image_singleton]; simp

lemma lebPos_Iic (a : ℝ≥0) : lebPos (Set.Iic a) = ENNReal.ofReal a := by
  have h : Set.Iic a = Set.Ioc 0 a ∪ {0} := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro hx; rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with h | h
      · exact Or.inr h.symm
      · exact Or.inl ⟨h, hx⟩
    · rintro (h | h)
      · exact h.2
      · rw [h]; exact zero_le
  rw [h, measure_union (by simp) (measurableSet_singleton _), lebPos_Ioc, lebPos_singleton]
  simp

end MonotoneMVJump.Compare.CE


