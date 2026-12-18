-- Prove2me | Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics
-- name    : DynThreshRD_Asymptotics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:33.252566+00:00
-- url     : https://prove2.me/theorems/e1a27b42-4fbb-508d-90b7-c41f111d4629
-- title:
--   Convergence in probability, o_p, events with probability tending to one, and convergence in distribution to centered (bivariate) Gaussians for size-n samples
-- statement:
--   For statistics X_n defined on the n-th sample space with probability measure μ_n: X_n →p x means μ_n{|X_n - x| ≥ ε} → 0 for every ε > 0; X_n = o_p(r_n) means μ_n{|X_n| ≥ ε r_n} → 0; events hold with probability tending to one when the measure of their complements tends to 0; X_n →d N(0, v) is weak convergence of the laws of X_n to the centered normal law with variance v (the Dirac mass at 0 if v = 0), and a pair converges to the bivariate centered Gaussian with covariance matrix S (Mathlib's TendstoInDistribution, which includes a.e.-measurability of the statistics).
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Sections 3 and Appendices C-D (o_p, →p, →d notation), pp. 9-11, 37-68

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # Stochastic convergence for size-`n` samples

The `n`-th statistic lives on its own probability space `Ω n` (the space of `n` i.i.d.
trajectories).  Probabilities of events defined by a statistic are the measure applied to the
event (an outer measure on non-measurable sets); for measurable statistics this is the usual
probability. -/

/-- Convergence in probability, `X_n →p x`. -/
def ConvInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => μ n {ω | ε ≤ |X n ω - x|}) atTop (𝓝 0)

/-- Stochastic little-o, `X_n = o_p(r_n)` for positive rates `r_n`: `X_n / r_n →p 0`. -/
def LittleOP {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => μ n {ω | ε * r n ≤ |X n ω|}) atTop (𝓝 0)

/-- Events `E n` hold with probability tending to one. -/
def ProbTendstoOne {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n => μ n (E n)ᶜ) atTop (𝓝 0)

/-- The centered normal law `N(0, v)` on `ℝ` (the Dirac mass at `0` when `v = 0`).  Every use
has `v ≥ 0`. -/
def normal0 (v : ℝ) : Measure ℝ := gaussianReal 0 v.toNNReal

instance (v : ℝ) : IsProbabilityMeasure (normal0 v) := by
  unfold normal0; infer_instance

/-- `X_n →d N(0, v)`: weak convergence of the laws of `X_n` to `N(0, v)` (Mathlib's
`TendstoInDistribution`, which includes a.e.-measurability of each `X_n`). -/
def ConvInDistNormal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X : ∀ n, Ω n → ℝ) (v : ℝ) : Prop :=
  TendstoInDistribution X atTop (fun x : ℝ => x) μ (normal0 v)

/-- A pair of reals as a vector of `EuclideanSpace ℝ (Fin 2)`. -/
def pair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- `(X_n, Y_n) →d N_2(0, S)`: weak convergence of the joint laws to the bivariate centered
Gaussian with covariance matrix `S` (Mathlib's `multivariateGaussian`; possibly degenerate). -/
def ConvInDistNormal2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X Y : ∀ n, Ω n → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Prop :=
  TendstoInDistribution (fun n ω => pair (X n ω) (Y n ω)) atTop
    (fun x : EuclideanSpace ℝ (Fin 2) => x) μ (multivariateGaussian 0 S)

end DynThreshRD

end


