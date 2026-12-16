-- Prove2me | Definitions.hex_90.hex_e9.Def_Chemotaxis_Paper1_WholeLineCauchyBUCNegativeSet
-- name    : Chemotaxis_Paper1_WholeLineCauchyBUCNegativeSet
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:42:49.165897+00:00
-- url     : https://prove2.me/theorems/90e91a96-92ac-5b33-98fa-dc09fd816519
-- title:
--   Local vanishing of truncated sources near strictly negative trajectory values
-- statement:
--   For $M\ge 0$, clamping a scalar to $[0,M]$ sends every $s\le 0$ to zero. For every choice of chemotaxis model parameters and $M\ge 0$, the truncated flux and reaction both vanish at any $x\in\mathbb R$ where a profile $u\colon\mathbb R\to\mathbb R$ satisfies $u(x)\le 0$. Let $T\in\mathbb R$ and let $U$ be a continuous trajectory from $[0,T]$ into $\operatorname{BUC}(\mathbb R)$ with the supremum norm. For any $t\in[0,T]$ and $x\in\mathbb R$ with $U(t)(x)<0$, strict negativity persists in a relative product neighborhood.
--   $$
--   \exists\,\varepsilon>0\quad \forall\,s\in[0,T]\quad \forall\,y\in\mathbb R\quad
--   \bigl(|s-t|<\varepsilon\ \land\ |y-x|<\varepsilon\bigr)\ \Longrightarrow\ U(s)(y)<0.
--   $$
--
--   For every choice of model parameters, $M\ge 0$, and $T\ge 0$, each strictly negative trajectory value thus has a relative product neighborhood on which both clamped source trajectories vanish. A single radius applies to both sources, with time restricted to $[0,T]$.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyBUCNegativeSet.lean, lines 21-89, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_2e.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem clampIcc_eq_zero_of_nonpos
    {M s : ℝ} (hM : 0 ≤ M) (hs : s ≤ 0) :
    clampIcc M s = 0 := by
  unfold clampIcc
  rw [min_eq_right (hs.trans hM), max_eq_left hs]
theorem wholeLineCauchyTruncatedFlux_eq_zero_of_nonpos
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ} {x : ℝ}
    (hx : u x ≤ 0) :
    wholeLineCauchyTruncatedFlux p M u x = 0 := by
  unfold wholeLineCauchyTruncatedFlux wholeLineChemotaxisFlux
    wholeLineCauchyClampProfile
  rw [clampIcc_eq_zero_of_nonpos hM hx]
  simp [Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le p.hm))]
theorem wholeLineCauchyTruncatedReaction_eq_zero_of_nonpos
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ} {x : ℝ}
    (hx : u x ≤ 0) :
    wholeLineCauchyTruncatedReaction p M u x = 0 := by
  unfold wholeLineCauchyTruncatedReaction
  rw [wholeLineCauchyShiftedReaction_eq]
  have hclamp : wholeLineCauchyClampProfile M u x = 0 :=
    clampIcc_eq_zero_of_nonpos hM hx
  rw [hclamp]
  simp
/-- A strict negative value of a continuous BUC trajectory persists on a
product metric neighborhood inside the compact time cylinder. -/
theorem wholeLineBUCTrajectory_negative_product_ball
    {T : ℝ} (U : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) (hneg : (U z).1 x < 0) :
    ∃ ε > 0, ∀ w : Set.Icc (0 : ℝ) T, ∀ y : ℝ,
      dist w z < ε → dist y x < ε → (U w).1 y < 0 := by
  let F : Set.Icc (0 : ℝ) T × ℝ → ℝ := fun q => (U q.1).1 q.2
  have hpre : F ⁻¹' Set.Iio 0 ∈ 𝓝 (z, x) :=
    (wholeLineBUCTrajectory_jointContinuous U).continuousAt
      (Iio_mem_nhds hneg)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩
  intro w y hw hy
  have hmem : (w, y) ∈ Metric.ball (z, x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hw, hy⟩
  simpa [F] using hball hmem
/-- Both clamped source trajectories vanish on the product neighborhood of a
strictly negative trajectory point. -/
theorem wholeLineCauchy_sourceTrajectories_zero_near_negative
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) (hneg : (U z).1 x < 0) :
    ∃ ε > 0, ∀ w : Set.Icc (0 : ℝ) T, ∀ y : ℝ,
      dist w z < ε → dist y x < ε →
        (wholeLineCauchyFluxSourceTrajectory p hM hT U w.1).1 y = 0 ∧
        (wholeLineCauchyReactionSourceTrajectory p hM hT U w.1).1 y = 0 := by
  rcases wholeLineBUCTrajectory_negative_product_ball U z x hneg with
    ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩
  intro w y hw hy
  have hwy : (U w).1 y ≤ 0 := (hball w y hw hy).le
  have hext : wholeLineBUCTrajectoryExtend hT U w.1 = U w := by
    exact wholeLineBUCTrajectoryExtend_eq hT U w.2
  constructor
  · simp only [wholeLineCauchyFluxSourceTrajectory,
      wholeLineCauchyTruncatedFluxBUC_apply, hext]
    exact wholeLineCauchyTruncatedFlux_eq_zero_of_nonpos p hM hwy
  · simp only [wholeLineCauchyReactionSourceTrajectory,
      wholeLineCauchyTruncatedReactionBUC_apply, hext]
    exact wholeLineCauchyTruncatedReaction_eq_zero_of_nonpos p hM hwy
end Chemotaxis.Paper1
end
end


