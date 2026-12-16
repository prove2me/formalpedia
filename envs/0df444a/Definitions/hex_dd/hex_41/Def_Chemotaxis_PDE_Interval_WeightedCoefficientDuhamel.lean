-- Prove2me | Definitions.hex_dd.hex_41.Def_Chemotaxis_PDE_Interval_WeightedCoefficientDuhamel
-- name    : Chemotaxis_PDE_Interval_WeightedCoefficientDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:14.072305+00:00
-- url     : https://prove2.me/theorems/dd41f586-0ed1-59be-85ce-ba867385559c
-- title:
--   Neumann spectral weights and the Bochner–Duhamel identity in square-summable coefficient space
-- statement:
--   For $L,\sigma\in\mathbb R$ and $n\in\mathbb N$, let $\lambda_n=(n\pi/L)^2$, with division by zero taken to be zero. When $L>0$, these are the eigenvalues of the negative Laplacian on $(0,L)$ with homogeneous Neumann conditions at both endpoints. For every real $L$ and every $n$, one has $\lambda_n\ge 0$ and $1+\lambda_n>0$. For a complex sequence $u$, the fractional energy summand is $(1+\lambda_n)^{2\sigma}|u_n|^2$, which equals $|(1+\lambda_n)^\sigma u_n|^2$. Write $u\in X^\sigma$ when these summands are summable, and denote its weighted realization by $Wu=((1+\lambda_n)^\sigma u_n)_{n\in\mathbb N}$ in the complete complex Hilbert space $\ell^2(\mathbb N;\mathbb C)$. For arbitrary real growth rates $(g_n)_{n\in\mathbb N}$, the diagonal multiplier at real time $r$ is given by $(S(r)u)_n=e^{rg_n}u_n$. As an auxiliary fact, each coordinate evaluation on $\ell^2$ is real-linear and continuous with norm at most one and commutes with any Bochner-integrable oriented interval integral.
--
--   Let $a,t\in\mathbb R$ with no ordering restriction, and let $c$ and $q$ be complex coefficient families indexed by real time. Assume $S(t-a)c(a)\in X^\sigma$ and, for every $s\in\mathbb R$, $S(t-s)q(s)\in X^\sigma$. Assume also that $s\mapsto W(S(t-s)q(s))$ is Bochner integrable with respect to Lebesgue measure between $a$ and $t$. Suppose that for every $n\in\mathbb N$ the scalar identity $c_n(t)=(S(t-a)c(a))_n+\int_a^t(S(t-s)q(s))_n\,ds$ holds, with the integral oriented from $a$ to $t$. If $c(t)\in X^\sigma$ is assumed, the scalar identities yield the following equality in $\ell^2$. The companion result gives $c(t)\in X^\sigma$ from the other hypotheses alone.
--
--   $$
--   Wc(t)=W(S(t-a)c(a))+\int_a^t W(S(t-s)q(s))\,ds.
--   $$
--
--   These results combine the scalar mode identities into a single mild identity in the weighted realization and supply the endpoint membership needed in a first-exit bootstrap without assuming it in advance.
-- source:
--   Chemotaxis/PDE/Interval/WeightedCoefficientDuhamel.lean, lines 14-109, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_91.hex_1c.Def_Chemotaxis_PDE_Interval_SectorialOperator
import Definitions.hex_57.hex_39.Def_Chemotaxis_PDE_Interval_WeightedCoefficientSpace
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
open scoped ENNReal
noncomputable section
/-- A coordinatewise complex Duhamel identity lifts to the complete weighted
`ell^2` realization.  All analytic work is exposed as membership and Bochner
integrability hypotheses; the conclusion contains no coordinatewise
interchange assumption. -/
theorem weightedCoeffToLp_mild_eq
    {L sigma a t : ℝ} {growth : ℕ → ℝ}
    {c source : ℝ → ℕ → ℂ}
    (hct : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma (c t) n)
    (hlinear : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma
        (diagonalSemigroupCoeff growth (t - a) (c a)) n)
    (hsource : ∀ s : ℝ, Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma
        (diagonalSemigroupCoeff growth (t - s) (source s)) n)
    (hint : IntervalIntegrable
      (fun s => weightedCoeffToLp L sigma
        (diagonalSemigroupCoeff growth (t - s) (source s))
        (hsource s)) volume a t)
    (hcoord : ∀ n : ℕ,
      c t n = diagonalSemigroupCoeff growth (t - a) (c a) n +
        ∫ s in a..t,
          diagonalSemigroupCoeff growth (t - s) (source s) n) :
    weightedCoeffToLp L sigma (c t) hct =
      weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - a) (c a)) hlinear +
        ∫ s in a..t, weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - s) (source s))
          (hsource s) := by
  ext n
  change
    weightedCoeffToLp L sigma (c t) hct n =
      weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - a) (c a)) hlinear n +
        (∫ s in a..t, weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - s) (source s))
          (hsource s)) n
  rw [coeffL2_intervalIntegral_apply hint n]
  simp only [weightedCoeffToLp_apply]
  unfold weightedCoeffSequence
  rw [hcoord n, mul_add]
  congr 1
  exact (intervalIntegral.integral_const_mul
    (((1 + neumannEigenvalue L n) ^ sigma : ℝ) : ℂ)
    (fun s => diagonalSemigroupCoeff growth (t - s) (source s) n)).symm
/-- A coordinatewise mild identity whose linear and Duhamel terms already
belong to weighted `ell^2` forces the target coefficient family itself to
belong to the same fractional space.  This is the endpoint-membership exit
needed by first-exit bootstraps. -/
theorem fractionalPowerEnergy_summable_of_mild
    {L sigma a t : ℝ} {growth : ℕ → ℝ}
    {c source : ℝ → ℕ → ℂ}
    (hlinear : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma
        (diagonalSemigroupCoeff growth (t - a) (c a)) n)
    (hsource : ∀ s : ℝ, Summable fun n : ℕ =>
      fractionalPowerEnergyTerm L sigma
        (diagonalSemigroupCoeff growth (t - s) (source s)) n)
    (hint : IntervalIntegrable
      (fun s => weightedCoeffToLp L sigma
        (diagonalSemigroupCoeff growth (t - s) (source s))
        (hsource s)) volume a t)
    (hcoord : ∀ n : ℕ,
      c t n = diagonalSemigroupCoeff growth (t - a) (c a) n +
        ∫ s in a..t,
          diagonalSemigroupCoeff growth (t - s) (source s) n) :
    Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma (c t) n := by
  let z : CoeffL2 :=
    weightedCoeffToLp L sigma
        (diagonalSemigroupCoeff growth (t - a) (c a)) hlinear +
      ∫ s in a..t, weightedCoeffToLp L sigma
        (diagonalSemigroupCoeff growth (t - s) (source s))
        (hsource s)
  have hzcoord : ∀ n : ℕ,
      z n = weightedCoeffSequence L sigma (c t) n := by
    intro n
    change
      weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - a) (c a)) hlinear n +
        (∫ s in a..t, weightedCoeffToLp L sigma
          (diagonalSemigroupCoeff growth (t - s) (source s))
          (hsource s)) n = weightedCoeffSequence L sigma (c t) n
    rw [coeffL2_intervalIntegral_apply hint n]
    simp only [weightedCoeffToLp_apply]
    unfold weightedCoeffSequence
    rw [hcoord n, mul_add]
    congr 1
    exact intervalIntegral.integral_const_mul
      (((1 + neumannEigenvalue L n) ^ sigma : ℝ) : ℂ)
      (fun s => diagonalSemigroupCoeff growth (t - s) (source s) n)
  have hzsum : Summable fun n : ℕ => ‖z n‖ ^ 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.memℓp z).summable hp
  exact hzsum.congr (fun n => by
    rw [hzcoord n, weightedCoeffSequence_norm_sq])
end
end Chemotaxis.PDE
end


