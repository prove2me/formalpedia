-- Prove2me | Definitions.hex_df.hex_6b.Def_Chemotaxis_HigherDim_Existence_HeatInterface
-- name    : Chemotaxis_HigherDim_Existence_HeatInterface
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:41.378557+00:00
-- url     : https://prove2.me/theorems/df6ba20e-42ad-5f27-b5ec-62be3894ddb2
-- title:
--   Neumann heat families and spatial norm continuity
-- statement:
--   For scalar functions on $\overline\Omega$, the Laplacian is defined as the trace of the second derivative taken within the closure, with $e_i$ denoting the standard coordinate vectors.
--   $$
--   \Delta f(x)=\sum_{i=1}^{n}D^2_{\overline\Omega}f(x)[e_i,e_i].
--   $$
--   Continuity in the spatial $C^1$, $C^2$, or $\theta$-Hölder norm on a time set $I$ requires the corresponding spatial regularity or finiteness at every $t\in I$ and convergence of the norm of $U(s)-U(t)$ to zero as $s\to t$ within $I$. A bounded linear operator on the space of bounded continuous functions is finite into the Hölder class when every image has finite Hölder norm and the image norms of the closed unit ball are bounded above. Its Hölder operator norm is the supremum of those norms together with zero.
--
--   A Neumann heat family consists of bounded linear heat operators $S(t)$ on the space of bounded continuous functions on $\overline\Omega$, together with bounded operators representing their actual time derivatives at positive times. The family is specified by the heat equation on the closure, the homogeneous Neumann boundary condition associated with the defining function, and continuity and order properties. Its initial and composition laws are
--   $$
--   S(0)=\mathrm{Id},\qquad S(s+t)=S(s)S(t)\quad\text{for all }s,t\ge 0.
--   $$
--
--   These definitions specify the spatial traces, relative time continuity, and Hölder operator bounds used to describe the evolution. They also distinguish the positive-time derivative of the evolution from the spatial Laplacian to which it is related by the heat equation.
-- source:
--   Chemotaxis/HigherDim/Existence/HeatInterface.lean, lines 20-105, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ}
/-- The trace of the second within derivative on the closure. -/
def heatLaplacian (Ω : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n,
    d2Within Ω f x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))
/-- Continuity in the spatial C¹ norm on a time set. -/
def C1TimeContinuous (Ω : Set (E n)) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, C1Regular Ω (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => c1Norm Ω (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)
/-- Continuity in the spatial C² norm on a time set. -/
def C2TimeContinuous (Ω : Set (E n)) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, C2Regular Ω (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)
/-- Continuity in a finite spatial Hölder norm on a time set. -/
def HolderTimeContinuous (Ω : Set (E n)) (θ : ℝ) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, HolderFinite Ω θ (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => holderNorm Ω θ (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)
/-- Hölder norms of the images of the closed unit ball. -/
def holderOperatorValues (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : Set ℝ :=
  {r | ∃ f : KFun Ω,
    ‖f‖ ≤ 1 ∧ r = holderNorm Ω θ (ambient Ω (A f))}
/-- Explicit finiteness of an operator with values in the Hölder class. -/
def HolderOperatorFinite (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : Prop :=
  (∀ f, HolderFinite Ω θ (ambient Ω (A f))) ∧
    BddAbove (holderOperatorValues Ω θ A)
/-- The real-valued norm for an operator into the Hölder class. -/
def holderOperatorNorm (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : ℝ :=
  sSup (insert 0 (holderOperatorValues Ω θ A))
/-- The concrete analytic properties of a Neumann heat family and its
positive-time operator derivative. -/
structure IsNeumannHeat (Ω : Set (E n)) (φ : E n → ℝ)
    (op dt : ℝ → KFun Ω →L[ℝ] KFun Ω) : Prop where
  /-- The initial operator is the identity. -/
  zero : op 0 = ContinuousLinearMap.id ℝ (KFun Ω)
  /-- The semigroup law for nonnegative times. -/
  add : ∀ s t, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  /-- Strong continuity includes the initial time. -/
  continuous : ∀ f, ContinuousOn (fun t => op t f) (Ici 0)
  /-- Operator-norm continuity is required only at positive times. -/
  norm_continuous : ContinuousOn op (Ioi 0)
  /-- The positive-time derivative is operator-norm continuous. -/
  dt_continuous : ContinuousOn dt (Ioi 0)
  /-- Positive-time differentiability in operator norm. -/
  hasDeriv : ∀ t, 0 < t → HasDerivAt op (dt t) t
  /-- Spatial second derivatives are continuous in time away from zero. -/
  classical : ∀ f, C2TimeContinuous Ω (Ioi 0) (fun t => op t f)
  /-- The heat equation, including the continuous boundary trace. -/
  equation : ∀ t, 0 < t → ∀ f, ∀ x ∈ closure Ω,
    ambient Ω (dt t f) x = heatLaplacian Ω (ambient Ω (op t f)) x
  /-- The spatial derivative has zero normal component. -/
  neumann : ∀ t, 0 < t → ∀ f, NeumannBC Ω φ (ambient Ω (op t f))
  /-- Positivity for nonnegative initial data. -/
  positive : ∀ t, 0 ≤ t → ∀ f,
    (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ op t f x
  /-- Constants are preserved. -/
  constant : ∀ t, 0 ≤ t → op t (1 : KFun Ω) = 1
  /-- Sup-norm contraction. -/
  contractive : ∀ t, 0 ≤ t → ∀ f, ‖op t f‖ ≤ ‖f‖
/-- A Neumann heat operator, together with its concrete derivative and laws. -/
structure NeumannHeat (Ω : Set (E n)) (φ : E n → ℝ) where
  /-- The heat operators on the Banach space of continuous bounded functions. -/
  op : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Their bounded operator derivative at positive times. -/
  dt : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- The heat, boundary, continuity and order properties. -/
  spec : IsNeumannHeat Ω φ op dt
end Chemotaxis.HigherDim.Existence
end
end


