-- Prove2me | solution 1 for C0Semigroup.exists_bound_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:34.693152+00:00
-- url     : https://prove2.me/submissions/0f467b69-1225-4b1b-bdb6-bcaa02e940c9

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup

set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)
namespace C0Semigroup
theorem _root_.solution [CompleteSpace X] :
    ∃ τ > 0, ∃ M ≥ 1, ∀ t, 0 ≤ t → t ≤ τ → ‖S.T t‖ ≤ M := by
  by_contra h
  -- otherwise, for every `n`, there is `t n ∈ [0, 1/(n+1)]` with `‖T (t n)‖ > n + 1`
  have key : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 < ‖S.T t‖ := by
    intro n
    by_contra hn
    push Not at hn
    exact h ⟨1 / ((n : ℝ) + 1), by positivity, (n : ℝ) + 1,
      le_add_of_nonneg_left (by positivity), hn⟩
  choose t ht0 htle htbig using key
  -- `t n → 0⁺`
  have ht_lim : Tendsto t atTop (nhdsWithin 0 (Set.Ici 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact squeeze_zero ht0 htle tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Filter.Eventually.of_forall (fun n => Set.mem_Ici.2 (ht0 n))
  -- for each `x`, the sequence `T (t n) x` converges to `x`, hence is bounded
  have hbdd : ∀ x : X, ∃ C, ∀ n, ‖S.T (t n) x‖ ≤ C := by
    intro x
    have hx : Tendsto (fun n => S.T (t n) x) atTop (𝓝 x) := (S.T_cont x).comp ht_lim
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hx)
    exact ⟨C, fun n => hC _ (Set.mem_range_self n)⟩
  -- Banach–Steinhaus: the norms `‖T (t n)‖` are bounded, contradiction
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 : ‖S.T (t n)‖ ≤ C := hC n
  have h2 := htbig n
  linarith
end C0Semigroup
