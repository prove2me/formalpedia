-- Prove2me | Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
-- name    : DeGiorgi_UnitBallApproximationCore_Profiles
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:46:13.441422+00:00
-- url     : https://prove2.me/theorems/4d4168ff-cbd5-50b9-ac26-537ed650b5a4
-- title:
--   Profiles
-- statement:
--   Definitions and structural lemmas for Profiles, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open Real in
lemma st_deriv_zero_neg {x : ℝ} (hx : x < 0) :
    deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact smoothTransition.zero_of_nonpos hy.le
  exact h.deriv_eq.trans (deriv_const x (0 : ℝ))
open Real in
lemma st_deriv_zero_gt {x : ℝ} (hx : 1 < x) :
    deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact smoothTransition.one_of_one_le hy.le
  exact h.deriv_eq.trans (deriv_const x (1 : ℝ))
open Real in
lemma smoothTransition_nnnorm_deriv_bounded :
    ∃ C : ℝ≥0, ∀ x : ℝ, ‖deriv smoothTransition x‖₊ ≤ C := by
  have h1 : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have h_cont : Continuous (deriv smoothTransition) := h1.continuous_deriv_one
  obtain ⟨M, -, hM_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) h_cont.norm.continuousOn
  have hbound : ∀ x : ℝ, ‖deriv smoothTransition x‖ ≤ ‖deriv smoothTransition M‖ := by
    intro x
    by_cases hx0 : x < 0
    · rw [st_deriv_zero_neg hx0, norm_zero]
      exact norm_nonneg _
    · by_cases hx1 : 1 < x
      · rw [st_deriv_zero_gt hx1, norm_zero]
        exact norm_nonneg _
      · push_neg at hx0 hx1
        exact Filter.eventually_principal.mp hM_max x (Set.mem_Icc.2 ⟨hx0, hx1⟩)
  refine ⟨⟨‖deriv smoothTransition M‖, norm_nonneg _⟩, fun x => ?_⟩
  change ‖deriv smoothTransition x‖ ≤ ‖deriv smoothTransition M‖
  exact hbound x
noncomputable def Mst : ℝ≥0 := smoothTransition_nnnorm_deriv_bounded.choose
def myCutoff (x₀ : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R - ‖x - x₀‖) / (R - r))
structure Cutoff (x₀ : E) (r R : ℝ) where
  toFun : E → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  nonneg : ∀ x, 0 ≤ toFun x
  le_one : ∀ x, toFun x ≤ 1
  eq_one : ∀ x ∈ Metric.ball x₀ r, toFun x = 1
  support_subset : tsupport toFun ⊆ Metric.closedBall x₀ R
  grad_bound : ∀ x, ‖fderiv ℝ toFun x‖ ≤ ↑Mst * (R - r)⁻¹
end DeGiorgi


