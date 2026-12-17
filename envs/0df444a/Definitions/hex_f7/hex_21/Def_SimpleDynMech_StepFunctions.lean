-- Prove2me | Definitions.hex_f7.hex_21.Def_SimpleDynMech_StepFunctions
-- name    : SimpleDynMech_StepFunctions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:59.684596+00:00
-- url     : https://prove2.me/theorems/f721037f-4993-5115-93bd-765f504a7251
-- title:
--   Lemma 4's problem: L¹(μ) functionals, monotone [0,1]-valued functions and step functions
-- statement:
--   For a finite measure $\mu$, continuous linear functionals $G_1,\dots,G_k$ on $L^1([0,1],\mu)$ and $b\in\mathbb R^k$, a function $h$ is **feasible** if it is non-decreasing on $[0,1]$, maps $[0,1]$ into $[0,1]$, and $G_i(h)\le b_i$ for all $i$ (where $h$ enters through its $L^1$ class). A **single-step function** is $x\mapsto\mathbf 1\{a\le x\}$ or $x\mapsto\mathbf 1\{a<x\}$ with $a\in[0,1]$. $h$ is a **monotone step function with at most $s$ steps** if on $[0,1]$ it is a nonnegative combination of $s$ single-step functions, and has **exactly $s$ steps** if it has at most $s$ but not at most $s-1$.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 4, p. 15; proof p. 16

import Mathlib

namespace SimpleDynMech

/-!
# Lemma 4's problem: monotone `[0,1]`-valued functions, `L¹(μ)` functionals, step functions

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Lemma 4 (p. 15) and its proof (p. 16).

**Formalization Note.**
* Following the proof (p. 16), the "linear, continuous, and bounded operators" `J, G_1, …, G_k`
  are continuous linear functionals on `L¹([0,1], μ)` for a finite measure `μ`; in Lean
  `Lp ℝ 1 (μ.restrict (Icc 0 1)) →L[ℝ] ℝ` with `μ` a finite measure on `ℝ`.
* `toL1 μ h` is the class of `h` in `L¹(μ)`; it is `0` when `h ∉ L¹(μ)`. Every function feasible
  for Lemma 4 is monotone with values in `[0,1]` on `[0,1]`, hence in `L¹(μ.restrict [0,1])`, so
  the junk branch is never taken on a feasible function.
* `IsL4Feasible μ G b h`: `h` is non-decreasing on `[0,1]`, maps `[0,1]` into `[0,1]`, and
  `G_i(h) ≤ b_i` for `i ∈ [k]` (`Fin k`).
* A single-step function (p. 16) is `x ↦ 1{a ≤ x}` or `x ↦ 1{a < x}` with `a ∈ [0,1]`
  (`singleStep a strict`). `HasAtMostSteps s h`: on `[0,1]`, `h` is a nonnegative combination of
  `s` single-step functions — a monotone step function with at most `s` steps.
  `HasExactlySteps s h`: at most `s` steps but not at most `s − 1`. -/

open MeasureTheory Set

open Classical in
/-- The class of `h` in `L¹(μ)` (and `0` if `h` is not integrable). -/
noncomputable def toL1 (μ : Measure ℝ) (h : ℝ → ℝ) : Lp ℝ 1 μ :=
  if hh : MemLp h 1 μ then hh.toLp h else 0

/-- Feasibility in Lemma 4: `h` non-decreasing on `[0,1]` with values in `[0,1]`, and
`G_i(h) ≤ b_i` for every `i`. -/
def IsL4Feasible (μ : Measure ℝ) {k : ℕ} (G : Fin k → Lp ℝ 1 (μ.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ)
    (b : Fin k → ℝ) (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Icc (0 : ℝ) 1) ∧ MapsTo h (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    ∀ i, G i (toL1 (μ.restrict (Icc (0 : ℝ) 1)) h) ≤ b i

/-- The single-step function `x ↦ 1{a < x}` (if `strict`) or `x ↦ 1{a ≤ x}` (otherwise). -/
noncomputable def singleStep (a : ℝ) (strict : Bool) (x : ℝ) : ℝ :=
  if strict then (if a < x then 1 else 0) else (if a ≤ x then 1 else 0)

/-- `h` is, on `[0,1]`, a monotone step function with at most `s` steps: a nonnegative combination
of `s` single-step functions with jump points in `[0,1]`. -/
def HasAtMostSteps (s : ℕ) (h : ℝ → ℝ) : Prop :=
  ∃ (a : Fin s → ℝ) (strict : Fin s → Bool) (α : Fin s → ℝ),
    (∀ i, a i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, 0 ≤ α i) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, h x = ∑ i, α i * singleStep (a i) (strict i) x

/-- `h` is a monotone step function with exactly `s` steps: at most `s` steps, and not fewer. -/
def HasExactlySteps (s : ℕ) (h : ℝ → ℝ) : Prop :=
  HasAtMostSteps s h ∧ ∀ s' < s, ¬ HasAtMostSteps s' h

end SimpleDynMech


