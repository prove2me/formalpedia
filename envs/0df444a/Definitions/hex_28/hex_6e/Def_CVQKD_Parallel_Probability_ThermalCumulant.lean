-- Prove2me | Definitions.hex_28.hex_6e.Def_CVQKD_Parallel_Probability_ThermalCumulant
-- name    : CVQKD_Parallel_Probability_ThermalCumulant
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:04.467223+00:00
-- url     : https://prove2.me/theorems/286e0409-9ebd-5e22-8e32-ec475a39d92b
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ThermalCumulant
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ThermalCumulant` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact scalar geometric cumulants and uniform analytic bounds. Specifically, it provides `geometricCumulant`, `geometricCumulantDeriv`, `geometricCumulantDeriv2`, `geometricCumulantDeriv2_le`, `geometricCumulantDeriv_zero`, `geometricCumulant_lower`, `geometricCumulant_upper`, `geometricCumulant_zero`, `geometric_denominator_pos`, `hasDerivAt_geometricCumulant`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ThermalCumulant` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ThermalCumulant.lean#L12-L182

import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact scalar geometric cumulants and uniform analytic bounds. -/
noncomputable section
namespace CVQKD.Parallel.Probability
open scoped BigOperators
open CVQKD.Components Set

/-- Positive-temperature cumulant, parameterized by q = -log r > 0. -/
def geometricCumulant (q z : ℝ) : ℝ :=
  -z * q * Real.exp (-q) / (1 - Real.exp (-q)) +
    Real.log (1 - Real.exp (-q)) - Real.log (1 - Real.exp ((z - 1) * q))

def geometricCumulantDeriv (q z : ℝ) : ℝ :=
  -q * Real.exp (-q) / (1 - Real.exp (-q)) +
    q * Real.exp ((z - 1) * q) / (1 - Real.exp ((z - 1) * q))

def geometricCumulantDeriv2 (q z : ℝ) : ℝ :=
  q ^ 2 * Real.exp ((z - 1) * q) / (1 - Real.exp ((z - 1) * q)) ^ 2

@[simp] theorem geometricCumulant_zero (q : ℝ) : geometricCumulant q 0 = 0 := by
  simp [geometricCumulant]

@[simp] theorem geometricCumulantDeriv_zero (q : ℝ) : geometricCumulantDeriv q 0 = 0 := by
  simp [geometricCumulantDeriv]
  ring

theorem geometric_denominator_pos {q z : ℝ} (hq : 0 < q) (hz : z < 1) :
    0 < 1 - Real.exp ((z - 1) * q) := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hz) hq))

theorem hasDerivAt_geometricCumulant {q z : ℝ} (hq : 0 < q) (hz : z < 1) :
    HasDerivAt (geometricCumulant q) (geometricCumulantDeriv q z) z := by
  have he : HasDerivAt (fun x : ℝ => Real.exp ((x - 1) * q))
      (q * Real.exp ((z - 1) * q)) z := by
    convert! (((hasDerivAt_id z).sub_const 1).mul_const q).exp using 1; dsimp; ring
  have hlog := ((hasDerivAt_const z (1 : ℝ)).sub he).log
    (geometric_denominator_pos hq hz).ne'
  convert! (((((hasDerivAt_id z).neg.mul_const q).mul_const (Real.exp (-q))).div_const
    (1 - Real.exp (-q))).add_const (Real.log (1 - Real.exp (-q)))).sub hlog using 1
  dsimp [geometricCumulant, geometricCumulantDeriv]; ring

theorem hasDerivAt_geometricCumulantDeriv {q z : ℝ} (hq : 0 < q) (hz : z < 1) :
    HasDerivAt (geometricCumulantDeriv q) (geometricCumulantDeriv2 q z) z := by
  have he : HasDerivAt (fun x : ℝ => Real.exp ((x - 1) * q))
      (q * Real.exp ((z - 1) * q)) z := by
    convert! (((hasDerivAt_id z).sub_const 1).mul_const q).exp using 1; dsimp; ring
  have hquot := (he.const_mul q).div ((hasDerivAt_const z (1 : ℝ)).sub he)
    (geometric_denominator_pos hq hz).ne'
  convert! hquot.const_add (-q * Real.exp (-q) / (1 - Real.exp (-q))) using 1
  dsimp [geometricCumulantDeriv, geometricCumulantDeriv2]; ring

/-- The sharp elementary exponential variance inequality. -/
theorem sq_mul_exp_le_exp_sub_one_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp x ≤ (Real.exp x - 1) ^ 2 := by
  have hs : x ≤ 2 * Real.sinh (x / 2) := by
    have := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)
    linarith
  have hs0 : 0 ≤ 2 * Real.sinh (x / 2) := le_trans hx hs
  have hsq := (sq_le_sq₀ hx hs0).mpr hs
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos x).le
  have hE : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hEH : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : (2 * Real.sinh (x / 2)) ^ 2 * Real.exp x = (Real.exp x - 1) ^ 2 := by
    rw [Real.sinh_eq, ← hE]
    calc
      (2 * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2)) ^ 2 * Real.exp (x / 2) ^ 2 =
          ((Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (x / 2)) ^ 2 := by ring
      _ = (Real.exp (x / 2) ^ 2 - 1) ^ 2 := by
        congr 1
        nlinarith only [hEH]
  rwa [hid] at hmul

/-- Uniform second-cumulant-derivative bound, with the manuscript constant 1. -/
theorem geometricCumulantDeriv2_le {q z : ℝ} (hq : 0 < q) (hz : z < 1) :
    geometricCumulantDeriv2 q z ≤ 1 / (1 - z) ^ 2 := by
  have hz0 : 0 < 1 - z := sub_pos.mpr hz
  have hx : 0 < (1 - z) * q := mul_pos hz0 hq
  have hvar := sq_mul_exp_le_exp_sub_one_sq hx.le
  have he : 0 < Real.exp ((1 - z) * q) := Real.exp_pos _
  have he1 : 0 < Real.exp ((1 - z) * q) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hrewrite : geometricCumulantDeriv2 q z =
      q ^ 2 * Real.exp ((1 - z) * q) / (Real.exp ((1 - z) * q) - 1) ^ 2 := by
    dsimp [geometricCumulantDeriv2]
    have hp : (z - 1) * q = -((1 - z) * q) := by ring
    rw [hp, Real.exp_neg]
    field_simp
  rw [hrewrite]
  apply (div_le_div_iff₀ (sq_pos_of_pos he1) (sq_pos_of_pos hz0)).mpr
  nlinarith only [hvar]

/-- Second derivative comparison with matching value and tangent at zero. -/
theorem le_of_secondDeriv_le {D : Set ℝ} {f f' f'' g g' g'' : ℝ → ℝ} {z : ℝ}
    (hD : Convex ℝ D) (h0 : 0 ∈ D) (hz : z ∈ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (hg : ∀ x ∈ D, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ D, HasDerivAt g' (g'' x) x)
    (hbound : ∀ x ∈ D, f'' x ≤ g'' x)
    (hvalue : f 0 = g 0) (htangent : f' 0 = g' 0) : f z ≤ g z := by
  have hconv : ConvexOn ℝ D (fun x => g x - f x) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg hD
      (f' := fun x => g' x - f' x) (f'' := fun x => g'' x - f'' x)
    · intro x hx
      exact ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact ((hg' x (interior_subset hx)).sub (hf' x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      exact sub_nonneg.mpr (hbound x (interior_subset hx))
  have hd0 : HasDerivAt (fun x => g x - f x) 0 0 := by
    convert! (hg 0 h0).sub (hf 0 h0) using 1; simp [htangent]
  rcases lt_trichotomy 0 z with hpos | hz0 | hneg
  · have hs := hconv.le_slope_of_hasDerivAt h0 hz hpos hd0
    rw [slope_def_field, hvalue, sub_self, sub_zero, sub_zero] at hs
    have hh := (le_div_iff₀ hpos).mp hs
    linarith
  · simpa [← hz0] using hvalue.le
  · have hs := hconv.slope_le_of_hasDerivAt hz h0 hneg hd0
    rw [slope_def_field, hvalue, sub_self, zero_sub] at hs
    simp only [zero_sub] at hs
    have := (div_le_iff₀ (neg_pos.mpr hneg)).mp hs
    linarith

/-- Upper sub-gamma cumulant bound with variance proxy and scale both one. -/
theorem geometricCumulant_upper {q z : ℝ} (hq : 0 < q) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    geometricCumulant q z ≤ z ^ 2 / (2 * (1 - z)) := by
  let g : ℝ → ℝ := fun x => x ^ 2 / (2 * (1 - x))
  let g' : ℝ → ℝ := fun x => (2 * x - x ^ 2) / (2 * (1 - x) ^ 2)
  let g'' : ℝ → ℝ := fun x => 1 / (1 - x) ^ 3
  have hg : ∀ x ∈ Icc 0 z, HasDerivAt g (g' x) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h := ((hasDerivAt_id x).pow 2).div
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2) (by simp [hx1])
    convert! h using 1; dsimp [g, g']; field_simp; ring
  have hg' : ∀ x ∈ Icc 0 z, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h := (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_id x).pow 2)).div
      ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).const_mul 2)
      (by simp [hx1])
    convert! h using 1; dsimp [g', g'']; field_simp; ring
  apply le_of_secondDeriv_le (convex_Icc 0 z) ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩
    (fun x hx => hasDerivAt_geometricCumulant hq (lt_of_le_of_lt hx.2 hz1))
    (fun x hx => hasDerivAt_geometricCumulantDeriv hq (lt_of_le_of_lt hx.2 hz1)) hg hg'
  · intro x hx
    have hxpos : 0 < 1 - x := by linarith [hx.2]
    apply (geometricCumulantDeriv2_le hq (by linarith [hx.2])).trans
    dsimp [g'']
    apply (div_le_div_iff₀ (pow_pos hxpos 2) (pow_pos hxpos 3)).mpr
    nlinarith [sq_nonneg (1 - x), mul_nonneg hx.1 (sq_nonneg (1 - x))]
  · simp [g]
  · simp [g']

/-- Lower sub-Gaussian cumulant bound, valid for every nonpositive tilt. -/
theorem geometricCumulant_lower {q z : ℝ} (hq : 0 < q) (hz : z ≤ 0) :
    geometricCumulant q z ≤ z ^ 2 / 2 := by
  have hg : ∀ x ∈ Icc z 0, HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    intro x hx
    convert! ((hasDerivAt_id x).pow 2).div_const 2 using 1; dsimp; ring
  have hg' : ∀ x ∈ Icc z 0, HasDerivAt (fun y : ℝ => y) 1 x := by
    intro x hx
    exact hasDerivAt_id x
  apply le_of_secondDeriv_le (convex_Icc z 0) ⟨hz, le_rfl⟩ ⟨le_rfl, hz⟩
    (fun x hx => hasDerivAt_geometricCumulant hq (lt_of_le_of_lt hx.2 zero_lt_one))
    (fun x hx => hasDerivAt_geometricCumulantDeriv hq (lt_of_le_of_lt hx.2 zero_lt_one)) hg hg'
  · intro x hx
    apply (geometricCumulantDeriv2_le hq (lt_of_le_of_lt hx.2 zero_lt_one)).trans
    apply (div_le_one (sq_pos_of_pos (by linarith [hx.2] : 0 < 1 - x))).mpr
    nlinarith [sq_nonneg x, hx.2]
  · simp
  · simp

end CVQKD.Parallel.Probability


