-- Prove2me | Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:01.542742+00:00
-- url     : https://prove2.me/theorems/11ba5d23-1c4c-5ea1-8453-8e46bdd32060
-- title:
--   Cap multiplication and bounded uniformly continuous history slices
-- statement:
--   For real $\eta,R,x$, the cap square root $w=w_{\eta,R}$ satisfies
--   $$
--   w(x)\le e^{\eta R},\qquad w'(x)=\frac{\eta w(x)}{1+e^{2\eta(x-R)}}.
--   $$
--   If $\eta\ge0$, then $|w'(x)|\le\eta e^{\eta R}$ and $w$ is Lipschitz with that constant. The definitions include pointwise multiplication $u\mapsto wu$ for $\eta\ge0$ and pointwise subtraction of profiles in $BUC(\mathbb R)$. An auxiliary estimate states that applying the same real translation to two profiles does not increase their supremum distance. For $M,T,\eta\ge0$ and real $R,c,t,s$, the two history slices are obtained by translating the difference of the corresponding whole-line Duhamel integrands for $U_2$ and $U_1$ by $ct$ and then multiplying by $w$. The gradient slice also carries the factor $-\chi$. The terminal-zero versions retain the respective slice for $s<t$ and equal the zero profile for $s\ge t$.
--
--   The auxiliary bounds justify the cap multiplier in $BUC(\mathbb R)$. The history definitions specify the cap-weighted, moving-frame integrands as $BUC(\mathbb R)$ profiles, with a separate extension that vanishes at and beyond the terminal time.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityActualL2History.lean, lines 15-348, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_2e.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamel
import Definitions.hex_be.hex_3d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrt_le_plateau
    (eta R x : ℝ) :
    capWeightSqrt eta R x ≤ Real.exp (eta * R) := by
  unfold capWeightSqrt
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      capWeight eta R x ≤ Real.exp (2 * eta * R) :=
        capWeight_le_plateau eta R x
      _ = Real.exp (eta * R) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
theorem capWeightSqrt_hasDerivAt
    (eta R x : ℝ) :
    HasDerivAt (capWeightSqrt eta R)
      (eta * capWeightSqrt eta R x /
        (1 + Real.exp (2 * eta * (x - R)))) x := by
  have h := (capWeight_hasDerivAt eta R x).sqrt
    (ne_of_gt (capWeight_pos eta R x))
  unfold capWeightSqrt
  convert h using 1
  have hs : Real.sqrt (capWeight eta R x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (capWeight_pos eta R x))
  field_simp [hs]
  rw [Real.sq_sqrt (capWeight_pos eta R x).le]
theorem capWeightSqrt_abs_deriv_le
    {eta : ℝ} (heta : 0 ≤ eta) (R x : ℝ) :
    |deriv (capWeightSqrt eta R) x| ≤
      eta * Real.exp (eta * R) := by
  rw [(capWeightSqrt_hasDerivAt eta R x).deriv,
    abs_of_nonneg (div_nonneg
      (mul_nonneg heta (capWeightSqrt_pos eta R x).le) (by positivity))]
  have hden : 1 ≤ 1 + Real.exp (2 * eta * (x - R)) := by
    linarith [Real.exp_pos (2 * eta * (x - R))]
  calc
    eta * capWeightSqrt eta R x /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        eta * capWeightSqrt eta R x :=
      div_le_self (mul_nonneg heta (capWeightSqrt_pos eta R x).le) hden
    _ ≤ eta * Real.exp (eta * R) :=
      mul_le_mul_of_nonneg_left (capWeightSqrt_le_plateau eta R x) heta
theorem capWeightSqrt_lipschitz
    {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    LipschitzWith (Real.toNNReal (eta * Real.exp (eta * R)))
      (capWeightSqrt eta R) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro x
    exact (capWeightSqrt_hasDerivAt eta R x).differentiableAt
  · intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (mul_nonneg heta (Real.exp_pos _).le)]
    exact capWeightSqrt_abs_deriv_le heta R x
/-- Pointwise multiplication by the fixed cap square root as a BUC map. -/
def capWeightSqrtMulBUC
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => capWeightSqrt eta R x * u.1 x)
    (uniformContinuous_mul_of_bounded
      (capWeightSqrt_lipschitz heta R).uniformContinuous u.2
      (fun x => by
        rw [abs_of_pos (capWeightSqrt_pos eta R x)]
        exact capWeightSqrt_le_plateau eta R x)
      (fun x => WholeLineBUC.abs_apply_le_norm u x))
    (Real.exp (eta * R) * ‖u‖)
    (fun x => by
      rw [abs_mul]
      exact mul_le_mul
        (by
          rw [abs_of_pos (capWeightSqrt_pos eta R x)]
          exact capWeightSqrt_le_plateau eta R x)
        (WholeLineBUC.abs_apply_le_norm u x)
        (abs_nonneg _) (Real.exp_pos _).le)
@[simp] theorem capWeightSqrtMulBUC_apply
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) (x : ℝ) :
    (capWeightSqrtMulBUC eta R heta u).1 x =
      capWeightSqrt eta R x * u.1 x := rfl
theorem wholeLineBUCTranslate_dist_le_prime
    (a : ℝ) (u v : WholeLineBUC) :
    dist (wholeLineBUCTranslate a u) (wholeLineBUCTranslate a v) ≤
      dist u v := by
  change dist (wholeLineBUCTranslate a u).1
      (wholeLineBUCTranslate a v).1 ≤ dist u.1 v.1
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  change dist (u.1 (x + a)) (v.1 (x + a)) ≤ dist u.1 v.1
  exact BoundedContinuousFunction.dist_coe_le_dist (x + a)
/-- Pointwise difference with an explicit BUC construction.  Keeping this
away from the reducible submodule's inherited `Sub` instance also makes the
topological continuity proof instance-stable. -/
def wholeLineBUCPointwiseSub (u v : WholeLineBUC) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => u.1 x - v.1 x)
    (u.2.sub v.2)
    (‖u‖ + ‖v‖)
    (fun x => by
      exact (abs_sub (u.1 x) (v.1 x)).trans
        (add_le_add (WholeLineBUC.abs_apply_le_norm u x)
          (WholeLineBUC.abs_apply_le_norm v x)))
@[simp] theorem wholeLineBUCPointwiseSub_apply
    (u v : WholeLineBUC) (x : ℝ) :
    (wholeLineBUCPointwiseSub u v).1 x = u.1 x - v.1 x := rfl
/-- The cap-conjugated chemotaxis slice in a moving-frame Picard comparison. -/
def capWeightedPicardChemotaxisBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    ((-p.χ) • wholeLineBUCTranslate (c * t)
      (wholeLineBUCPointwiseSub
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))
/-- BUC-valued cap-conjugated reaction history. -/
def capWeightedPicardReactionBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCTranslate (c * t)
      (wholeLineBUCPointwiseSub
        (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s)))
/-- Terminal-zero totalization of the BUC chemotaxis history. -/
def capWeightedPicardChemotaxisBUCHistoryIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  if s < t then
    capWeightedPicardChemotaxisBUCHistory
      p hM hT eta R c heta U₂ U₁ t s
  else 0
/-- Terminal-zero totalization of the BUC reaction history. -/
def capWeightedPicardReactionBUCHistoryIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c : ℝ) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (t s : ℝ) : WholeLineBUC :=
  if s < t then
    capWeightedPicardReactionBUCHistory
      p hM hT eta R c heta U₂ U₁ t s
  else 0
end Chemotaxis.Paper1
end
end


