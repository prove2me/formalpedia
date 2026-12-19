-- Prove2me | Definitions.hex_7a.hex_9c.Def_AirrW2CubeIncreasingMix
-- name    : AirrW2CubeIncreasingMix
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:43:03.926023+00:00
-- url     : https://prove2.me/theorems/7a9cff24-501b-5475-9a86-e96aeb9b9414
-- title:
--   Glauber Chain, Dirichlet Form, Variance, and Total Variation on Increasing Sets of $\{0,1\}^n$
-- statement:
--   Exact finite-sum definitions on the Boolean cube `Fin n -> Bool`: increasing sets `IsIncreasing A`, density `density A`, single-bit-refresh Glauber kernel `glauberP A`, uniform variance `varA`, Dirichlet form `dirichletA`, and $t$-step total-variation distance `tvDist`.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-2EHWHRRYEC8GKT1C`](https://airr.science/papers/ARR-2026-2EHWHRRYEC8GKT1C/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2EHWHRRYEC8GKT1C, https://airr.science/papers/ARR-2026-2EHWHRRYEC8GKT1C/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-2EHWHRRYEC8GKT1C)
  Mixing and Logarithmic Spectral Gap on Increasing Sets of the Discrete Cube (Cohen's Conjecture)
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AirrW2CubeIncreasingMix

open Finset

/-- A vertex of the `n`-dimensional Boolean cube `{0, 1}^n`. -/
abbrev CubePoint (n : ℕ) := Fin n → Bool

/-- Coordinatewise partial order on `{0, 1}^n`. -/
def cubeLe {n : ℕ} (x y : CubePoint n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

/-- An increasing (upward-closed) subset `A ⊆ {0, 1}^n`. -/
def IsIncreasing {n : ℕ} (A : Finset (CubePoint n)) : Prop :=
  ∀ x y : CubePoint n, x ∈ A → cubeLe x y → y ∈ A

/-- Flip coordinate `i` of `x` to value `b`. -/
def setBit {n : ℕ} (x : CubePoint n) (i : Fin n) (b : Bool) : CubePoint n :=
  fun j => if j = i then b else x j

/-- Density `a = |A| / 2^n` of `A ⊆ {0, 1}^n`. -/
noncomputable def density {n : ℕ} (A : Finset (CubePoint n)) : ℝ :=
  (A.card : ℝ) / ((2 : ℝ) ^ n)

/-- Single-step Glauber transition probability `P_A(x, y)` for `x, y ∈ A`:
    pick a uniform coordinate `i ∈ Fin n` and uniform bit `b ∈ Bool`, move to `setBit x i b`
    if it belongs to `A`, otherwise stay at `x`. -/
noncomputable def glauberP {n : ℕ} (A : Finset (CubePoint n)) (x y : CubePoint n) : ℝ :=
  if x ≠ y then
    ((Finset.univ.filter (fun i : Fin n => setBit x i (!(x i)) = y ∧ y ∈ A)).card : ℝ) / (2 * (n : ℝ))
  else
    1 - ((Finset.univ.filter (fun i : Fin n => setBit x i (!(x i)) ∈ A)).card : ℝ) / (2 * (n : ℝ))

/-- Uniform expectation of `f` on `A`. -/
noncomputable def meanA {n : ℕ} (A : Finset (CubePoint n)) (f : CubePoint n → ℝ) : ℝ :=
  (∑ x ∈ A, f x) / (A.card : ℝ)

/-- Uniform variance of `f` on `A`. -/
noncomputable def varA {n : ℕ} (A : Finset (CubePoint n)) (f : CubePoint n → ℝ) : ℝ :=
  (∑ x ∈ A, (f x - meanA A f) ^ 2) / (A.card : ℝ)

/-- Dirichlet form `E_A(f, f) = (1 / (2 |A|)) ∑_{x, y ∈ A} P_A(x, y) (f(x) - f(y))^2`. -/
noncomputable def dirichletA {n : ℕ} (A : Finset (CubePoint n)) (f : CubePoint n → ℝ) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ A, glauberP A x y * (f x - f y) ^ 2) / (2 * (A.card : ℝ))

/-- `t`-step transition kernel `P_A^t(x, y)` on `A`. -/
noncomputable def glauberPow {n : ℕ} (A : Finset (CubePoint n)) :
    ℕ → CubePoint n → CubePoint n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ A, glauberPow A t x z * glauberP A z y

/-- Total variation distance at step `t` from starting state `x ∈ A` to uniform on `A`. -/
noncomputable def tvDist {n : ℕ} (A : Finset (CubePoint n)) (t : ℕ) (x : CubePoint n) : ℝ :=
  (1 / 2 : ℝ) * ∑ y ∈ A, |glauberPow A t x y - 1 / (A.card : ℝ)|

/-- Helper: flipping bit `i` twice recovers `x`. -/
theorem setBit_not_invol {n : ℕ} (x : CubePoint n) (i : Fin n) :
    setBit (setBit x i (!(x i))) i (!(setBit x i (!(x i)) i)) = x := by
  ext j
  unfold setBit
  by_cases h : j = i
  · subst h; simp
  · simp [h]

end AirrW2CubeIncreasingMix


