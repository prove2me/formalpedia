-- Prove2me | Definitions.hex_0d.hex_2e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveTrajectory
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityWaveTrajectory
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:43.726286+00:00
-- url     : https://prove2.me/theorems/0d2eb546-eb8e-5d7d-8968-b4f4978e8437
-- title:
--   Continuous trajectories of translated whole-line profiles
-- statement:
--   Let $U$ be uniformly continuous on $\mathbb R$ with $|U(x)|\le M$ for every $x\in\mathbb R$. For a real speed $c$, define the translated profile at time $t$ by
--   $$
--   U_t(x)=U(x-ct).
--   $$
--   Each translate is bounded and uniformly continuous with the same bound $M$. As an auxiliary fact, the map from real time to the space of bounded uniformly continuous functions is continuous in the supremum norm. The collection also defines the corresponding trajectory with a prescribed shift parameter on $[0,T]$ for $T\ge0$.
--
--   These definitions and the continuity fact allow a translated wave profile to be used as a time-continuous whole-line trajectory.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveTrajectory.lean, lines 12-82, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_71.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyBUC
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineTranslatedProfileBUC
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c t : ℝ) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => U (x - c * t))
    (hUunif.comp (by
      simpa only [id_eq] using
        (uniformContinuous_id.sub
          (uniformContinuous_const : UniformContinuous (fun _ : ℝ => c * t)))))
    M (fun x => hUM (x - c * t))
@[simp] theorem wholeLineTranslatedProfileBUC_apply
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c t x : ℝ) :
    (wholeLineTranslatedProfileBUC U hUunif M hUM c t).1 x =
      U (x - c * t) :=
  rfl
theorem wholeLineTranslatedProfileBUC_continuous
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c : ℝ) :
    Continuous (fun t : ℝ =>
      wholeLineTranslatedProfileBUC U hUunif M hUM c t) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff.mp hUunif (ε / 2) (half_pos hε)
  refine ⟨δ / (|c| + 1), div_pos hδ (by positivity), ?_⟩
  intro s hst
  have harg : ∀ x : ℝ,
      dist (x - c * s) (x - c * t) < δ := by
    intro x
    rw [Real.dist_eq, show (x - c * s) - (x - c * t) = c * (t - s) by ring,
      abs_mul]
    have hst' : |s - t| < δ / (|c| + 1) := by
      simpa [Real.dist_eq] using hst
    have hc_nonneg : 0 ≤ |c| := abs_nonneg c
    have hc_lt : |c| < |c| + 1 := by linarith
    have hmul_le : |c| * |s - t| ≤ (|c| + 1) * |s - t| :=
      mul_le_mul_of_nonneg_right hc_lt.le (abs_nonneg _)
    have hmul_lt : (|c| + 1) * |s - t| <
        (|c| + 1) * (δ / (|c| + 1)) :=
      mul_lt_mul_of_pos_left hst' (by positivity)
    have hmul : |c| * |s - t| < (|c| + 1) * (δ / (|c| + 1)) :=
      hmul_le.trans_lt hmul_lt
    rw [abs_sub_comm]
    rw [mul_div_cancel₀ δ (by positivity : |c| + 1 ≠ 0)] at hmul
    exact hmul
  change dist
      (wholeLineTranslatedProfileBUC U hUunif M hUM c s).1
      (wholeLineTranslatedProfileBUC U hUunif M hUM c t).1 < ε
  apply lt_of_le_of_lt (b := ε / 2)
  · rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
    intro x
    change dist (U (x - c * s)) (U (x - c * t)) ≤ ε / 2
    exact (hmod (harg x)).le
  · linarith
def wholeLineTranslatedProfileTrajectoryFrom
    {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c a : ℝ) :
    WholeLineBUCTrajectory T := by
  have _ := hT
  exact ⟨fun z => wholeLineTranslatedProfileBUC U hUunif M hUM c (a + z.1),
    (wholeLineTranslatedProfileBUC_continuous U hUunif M hUM c).comp
      (continuous_const.add continuous_subtype_val)⟩
end Chemotaxis.Paper1
end
end


