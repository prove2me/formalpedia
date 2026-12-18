-- Prove2me | Definitions.hex_26.hex_05.Def_StochOptCoupling_LSDOrbit
-- name    : StochOptCoupling_LSDOrbit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:36.765255+00:00
-- url     : https://prove2.me/theorems/2605360d-2663-5973-bc14-6b258aa1b7d8
-- title:
--   Section 3.2: the stochastic dominance order on [0,1]ⁿ, LSD(µ), monotone envelope regions, strict monotone contact, downward staircase-like regions and downward transport
-- statement:
--   Let $X=[0,1]^n$ with the coordinatewise order.
--
--   - The **nondecreasing test cone** consists of the bounded upper semicontinuous nondecreasing functions on $[0,1]^n$. Write $\operatorname{LSD}(\mu)=\{\nu:\nu\preceq_{\text{nondecreasing}}\mu\}$.
--   - For $f:[0,1]^n\to\mathbb R$, $\bar f$ is the $C$-envelope for this cone, the monotone envelope.
--   - $S=\{x:\bar f(x)=f(x)\}$; $R_z=\{x:\bar f(x)=z\}$; $T_z=S\cap R_z$.
--   - $f$ has a **strict monotone contact** if, for Lebesgue-a.e. $x\in S$, $f(x)>f(y)$ for every $y\le x$ with $y\ne x$.
--   - The region $S^c_z$ is **downward staircase-like** with the upward-closed set $A$ if $R_z\setminus A=\bigcup_{\underline x\in T_z}(\{x:x\ge\underline x\}\setminus A)$ and the sets in this union are pairwise disjoint.
--   - $\eta$ is the **unique downward transport** of $x$ if, with $z=\bar f(x)$, the region $S^c_z$ is downward staircase-like with some upward-closed $A$ such that $x\in R_z\setminus A$, and $\eta=\delta_{\underline x}$ for a point $\underline x\in T_z$ with $\underline x\le x$. Disjointness makes $\underline x$ unique.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 3.2, Multidimensional Stochastic Dominance, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone

open MeasureTheory

namespace StochOptCoupling

variable {n : ℕ}

/-- The unit cube `[0,1]ⁿ` with the coordinatewise order (Section 3.2, p. 21). -/
abbrev unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- The test cone of the stochastic dominance order on `[0,1]ⁿ` (p. 21): the bounded upper
semicontinuous nondecreasing (coordinatewise) functions. -/
def monoCone (n : ℕ) : Set (unitCube n → ℝ) :=
  {g | IsBddUSC g ∧ Monotone g}

/-- `LSD(μ) = {ν : ν ⪯_nondecreasing μ}` (p. 20). -/
def LSD (μ : ProbabilityMeasure (unitCube n)) : Set (ProbabilityMeasure (unitCube n)) :=
  orbit (monoCone n) μ

/-- The monotone envelope `f̄` (the `C`-envelope for the nondecreasing cone, p. 21). -/
noncomputable def monoEnvelope (f : unitCube n → ℝ) : unitCube n → ℝ :=
  envelope (monoCone n) f

/-- `S = {x : f̄(x) = f(x)}` (p. 21). -/
def lsdContactSet (f : unitCube n → ℝ) : Set (unitCube n) :=
  {x | monoEnvelope f x = f x}

/-- `R_z = {x : f̄(x) = z}` (p. 21). -/
def levelRegion (f : unitCube n → ℝ) (z : ℝ) : Set (unitCube n) :=
  {x | monoEnvelope f x = z}

/-- `T_z = S ∩ R_z = {x : f̄(x) = f(x) = z}` (p. 21). -/
def levelTouch (f : unitCube n → ℝ) (z : ℝ) : Set (unitCube n) :=
  lsdContactSet f ∩ levelRegion f z

/-- Strict monotone contact (p. 21): for Lebesgue-a.e. `x ∈ S`, `f(x) > f(y)` for every `y ≤ x`,
`y ≠ x`. -/
def HasStrictMonoContact (f : unitCube n → ℝ) : Prop :=
  ∀ᵐ x ∂(lebOn (unitCube n)), x ∈ lsdContactSet f → ∀ y, y ≤ x → y ≠ x → f y < f x

/-- The monotone envelope region `S^c_z` is downward staircase-like with the upward-closed set `A`
(p. 21): `R_z \ A` is the disjoint union over `x̲ ∈ T_z` of `{x : x ≥ x̲} \ A`. -/
def IsDownwardStaircase (f : unitCube n → ℝ) (z : ℝ) (A : Set (unitCube n)) : Prop :=
  IsUpperSet A ∧ levelRegion f z \ A = (⋃ y ∈ levelTouch f z, {x | y ≤ x} \ A) ∧
    (levelTouch f z).PairwiseDisjoint (fun y => {x | y ≤ x} \ A)

/-- `η` is the unique downward transport of `x` (p. 21): with `z = f̄(x)`, the region `S^c_z` is
downward staircase-like with some upward-closed `A` such that `x ∈ R_z \ A`, and `η = δ_{x̲}` for the
point `x̲ ∈ T_z` with `x̲ ≤ x`. -/
def IsDownwardTransport (f : unitCube n → ℝ) (x : unitCube n) (η : Measure (unitCube n)) : Prop :=
  ∃ A : Set (unitCube n), IsDownwardStaircase f (monoEnvelope f x) A ∧
    x ∈ levelRegion f (monoEnvelope f x) \ A ∧
    ∃ y ∈ levelTouch f (monoEnvelope f x), y ≤ x ∧ η = Measure.dirac y

end StochOptCoupling


