-- Prove2me | Definitions.hex_3b.hex_97.Def_MonotoneMVJump_CE_Pred
-- name    : MonotoneMVJump_CE_Pred
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:57:11.191159+00:00
-- url     : https://prove2.me/theorems/3b97a2d1-e246-5e1f-a798-5ca171e95e9e
-- title:
--   Adapted left-continuous processes are predictable
-- statement:
--   Let $Y$ be an adapted real process on $[0,\infty)$ whose paths are left-continuous at every $u>0$. Then $(u,\omega)\mapsto Y_u(\omega)$ is measurable for the predictable σ-algebra. The proof approximates $Y$ by the dyadic processes $Y^{(n)}_u=Y_{(\lceil u2^n\rceil-1)/2^n}$ ($u>0$), which are predictable step processes, and passes to the pointwise limit.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_16.hex_0a.Def_MonotoneMVJump_CE_CF

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)

/-- the dyadic left end point `(⌈u 2ⁿ⌉ - 1) / 2ⁿ` -/
noncomputable def dyL (n : ℕ) (u : ℝ≥0) : ℝ≥0 := ((⌈u * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n

lemma mem_Ioc_dy_iff (n k : ℕ) {u : ℝ≥0} :
    u ∈ Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k : ℝ≥0) + 1) / 2 ^ n) ↔ ⌈u * 2 ^ n⌉₊ = k + 1 := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), Set.mem_Ioc, div_lt_iff₀ h2, le_div_iff₀ h2]
  simp

lemma dyL_eq (n : ℕ) {u : ℝ≥0} (hu : 0 < u) :
    ∃ k : ℕ, u ∈ Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k : ℝ≥0) + 1) / 2 ^ n) ∧ dyL n u = k / 2 ^ n := by
  have h1 : 1 ≤ ⌈u * 2 ^ n⌉₊ := by
    rw [Nat.one_le_ceil_iff]; exact mul_pos hu (pow_pos (by norm_num) n)
  refine ⟨⌈u * 2 ^ n⌉₊ - 1, ?_, rfl⟩
  rw [mem_Ioc_dy_iff]; omega

lemma dyL_lt (n : ℕ) {u : ℝ≥0} (hu : 0 < u) : dyL n u < u := by
  obtain ⟨k, hk, he⟩ := dyL_eq n hu
  rw [he]; exact hk.1

lemma sub_le_dyL (n : ℕ) {u : ℝ≥0} (hu : 0 < u) : (u : ℝ) - (1 / 2) ^ n ≤ dyL n u := by
  obtain ⟨k, hk, he⟩ := dyL_eq n hu
  rw [he]
  have h2 := hk.2
  have h2' : (u : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ n := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  push_cast
  rw [div_pow, one_pow]
  rw [add_div] at h2'
  linarith

lemma tendsto_dyL {u : ℝ≥0} (hu : 0 < u) : Tendsto (fun n => dyL n u) atTop (𝓝[<] u) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => dyL_lt n hu⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
    lt_trans (by exact_mod_cast dyL_lt n hu) ha⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ha) (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.2 ⟨m, fun n hn => ?_⟩
  have h1 : ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have := sub_le_dyL n hu
  linarith

/-- the dyadic approximation of a process -/
noncomputable def dyY (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (q : ℝ≥0 × Ω) : ℝ :=
  if q.1 = 0 then Y 0 q.2 else Y (dyL n q.1) q.2

lemma measurable_dyY (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ t, Measurable[𝓕 t] (Y t)) (n : ℕ) :
    Measurable[𝓕.predictable] (dyY Y n) := by
  intro B hB
  have heq : dyY Y n ⁻¹' B = ({0} ×ˢ (Y 0 ⁻¹' B)) ∪
      ⋃ k : ℕ, Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k : ℝ≥0) + 1) / 2 ^ n) ×ˢ
        (Y ((k : ℝ≥0) / 2 ^ n) ⁻¹' B) := by
    ext ⟨u, ω⟩
    simp only [Set.mem_preimage, dyY, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_iUnion]
    by_cases hu : u = 0
    · subst hu
      simp only [if_true, true_and]
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, hk, _⟩)
        · exact h
        · exact absurd hk.1 (not_lt.2 zero_le)
    · have hu' : 0 < u := pos_iff_ne_zero.2 hu
      simp only [hu, if_false, false_and, false_or]
      obtain ⟨k, hk, he⟩ := dyL_eq n hu'
      rw [he]
      constructor
      · exact fun h => ⟨k, hk, h⟩
      · rintro ⟨k', hk', h⟩
        have : k = k' := by
          have a1 := (mem_Ioc_dy_iff n k).1 hk
          have a2 := (mem_Ioc_dy_iff n k').1 hk'
          omega
        subst this; exact h
  rw [heq]
  refine MeasurableSet.union (Cgen_meas 𝓕 (Or.inr ⟨_, hY 0 hB, rfl⟩))
    (MeasurableSet.iUnion fun k => Cgen_meas 𝓕 (Or.inl ⟨_, _, _, hY _ hB, rfl⟩))

/-- An adapted process whose paths are left-continuous on `(0, ∞)` is predictable. -/
theorem predictable_of_leftCont (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ t, Measurable[𝓕 t] (Y t))
    (hL : ∀ ω (u : ℝ≥0), 0 < u → Tendsto (fun v => Y v ω) (𝓝[<] u) (𝓝 (Y u ω))) :
    Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω => Y q.1 q.2) := by
  refine @measurable_of_tendsto_metrizable _ _ 𝓕.predictable _ _ _ _ _ _
    (measurable_dyY 𝓕 Y hY) (tendsto_pi_nhds.2 fun q => ?_)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ q.1) with h | h
  · simp only [dyY, ← h, if_true]
    exact tendsto_const_nhds
  · simp only [dyY, h.ne', if_false]
    exact (hL q.2 q.1 h).comp (tendsto_dyL h)

end MonotoneMVJump.Compare.CE


