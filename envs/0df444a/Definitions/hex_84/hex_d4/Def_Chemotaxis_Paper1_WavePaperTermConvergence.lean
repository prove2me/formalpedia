-- Prove2me | Definitions.hex_84.hex_d4.Def_Chemotaxis_Paper1_WavePaperTermConvergence
-- name    : Chemotaxis_Paper1_WavePaperTermConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:42.197248+00:00
-- url     : https://prove2.me/theorems/84d42427-1eac-5459-ba7f-b72b4ca818c5
-- title:
--   Wave-operator terms and second-derivative control
-- statement:
--   A function $f$ on $\mathbb R$ is locally bounded on compact sets if for every $r>0$ there exists $B\ge0$ such that $|f(x)|\le B$ for all $x\in[-r,r]$. For the frozen elliptic field $V$ associated with $u$, the separately defined wave terms are
--   $$
--   W'',\qquad cW',\qquad -\chi mW^{m-1}V'W',\qquad W\bigl[1-\chi W^{m-1}V-(W^\alpha-\chi W^{m+\gamma-1})\bigr].
--   $$
--   The unscaled chemotactic product and the reaction bracket are also defined separately. With $\Delta$ denoting the Green discriminant factor and $\Lambda$ the first-derivative bound parameter, the source-bound scale is $B_R=\Lambda/(2\Delta^{-1})$ and the second-derivative bound scale is $B_R+|c|\Lambda+|\lambda|M$. As an auxiliary identity, if $\lambda>0$ and the step has the prescribed Green analytic data with source $R$, then $W''(x)=-R(x)-cW'(x)+\lambda W(x)$ for every real $x$.
--
--   The decomposition gives separate quantities for termwise convergence analysis. The resolvent identity expresses the diffusion term in terms of the source, the slope, and the profile, while the bound scales record their contributions to second-derivative control.
-- source:
--   Chemotaxis/Paper1/WavePaperTermConvergence.lean, lines 124-524, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_51.hex_00.Def_Chemotaxis_Paper1_WavePaperRotheConstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
def LocallyBoundedOnCompacts (f : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∃ B, 0 ≤ B ∧ ∀ x, x ∈ Set.Icc (-R) R → |f x| ≤ B
def paperWaveD2Term (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => iteratedDeriv 2 W x
def paperWaveDriftTerm (c : ℝ) (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => c * deriv W x
def paperWaveChemCore (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    (W x) ^ (p.m - 1) * (deriv (frozenElliptic p u) x * deriv W x)
def paperWaveChemTerm (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -(p.χ * p.m * paperWaveChemCore p u W x)
def paperWaveReactionBracket (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x =>
    1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)
      - ((W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1))
def paperWaveReactionTerm (p : CMParams) (u W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x * paperWaveReactionBracket p u W x
def paperStepRBoundFromLambda (c lam Λ : ℝ) : ℝ :=
  Λ / (2 * (greenDelta c lam)⁻¹)
def paperStepC2Bound (c lam M Λ : ℝ) : ℝ :=
  paperStepRBoundFromLambda c lam Λ + |c| * Λ + |lam| * M
theorem paperStep_iteratedDeriv_two_eq
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      iteratedDeriv 2 W x =
        -ha.R x - c * deriv W x + lam * W x := by
  intro x
  have hL :
      iteratedDeriv 2 W x + c * deriv W x - lam * W x = -ha.R x := by
    have h2 :
        iteratedDeriv 2 W x =
          iteratedDeriv 2 (fun y => greenConv c lam ha.R y) x :=
      congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f x) ha.green_repr
    have h1 :
        deriv W x = deriv (fun y => greenConv c lam ha.R y) x :=
      congrArg (fun f : ℝ → ℝ => deriv f x) ha.green_repr
    have h0 : W x = greenConv c lam ha.R x := congrFun ha.green_repr x
    calc
      iteratedDeriv 2 W x + c * deriv W x - lam * W x
          = iteratedDeriv 2 (fun y => greenConv c lam ha.R y) x
              + c * deriv (fun y => greenConv c lam ha.R y) x
              - lam * (fun y => greenConv c lam ha.R y) x := by
            rw [h2, h1, h0]
      _ = -ha.R x :=
        greenConv_variation_negative
          (c := c) (lam := lam) hlam ha.R_cont ha.R_hi ha.R_lo x
  linarith
end Chemotaxis.Paper1
end
end


