-- Prove2me | solution 1 for DeGiorgi.myCutoff_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:47:13.401159+00:00
-- url     : https://prove2.me/submissions/a16be1b4-0110-43d8-b0bd-84adb4dc94c3

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ (⊤ : ℕ∞) (myCutoff x₀ r R) := by
  have hRr : (0 : ℝ) < R - r := sub_pos.2 hrR
  rw [contDiff_iff_contDiffAt]
  intro x
  unfold myCutoff
  rcases eq_or_ne (x - x₀) 0 with hx | hx
  · have hxx : x = x₀ := sub_eq_zero.mp hx
    subst x
    have harg : ContinuousAt (fun y : E => (R - ‖y - x₀‖) / (R - r)) x₀ := by
      apply ContinuousAt.div
      · exact continuousAt_const.sub (continuous_norm.continuousAt.comp
          (continuousAt_id.sub continuousAt_const))
      · exact continuousAt_const
      · exact hRr.ne'
    have hgt : 1 < (fun y : E => (R - ‖y - x₀‖) / (R - r)) x₀ := by
      simp
      rw [one_lt_div hRr]
      linarith
    have hge1 : ∀ᶠ y in 𝓝 x₀, 1 ≤ (R - ‖y - x₀‖) / (R - r) :=
      harg.eventually (Ioi_mem_nhds hgt) |>.mono fun y hy => le_of_lt hy
    have hconst : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)) x₀ := contDiffAt_const
    exact hconst.congr_of_eventuallyEq
      (hge1.mono fun y hy => Real.smoothTransition.one_of_one_le hy)
  · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => ‖y - x₀‖) x :=
      (contDiffAt_norm ℝ hx).comp x (contDiffAt_id.sub contDiffAt_const)
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => (R - ‖y - x₀‖) / (R - r)) x :=
      (contDiffAt_const.sub hnorm).div contDiffAt_const hRr.ne'
    have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) Real.smoothTransition
        ((R - ‖x - x₀‖) / (R - r)) := Real.smoothTransition.contDiffAt
    exact ContDiffAt.comp
      (f := fun y : E => (R - ‖y - x₀‖) / (R - r))
      (g := Real.smoothTransition) x hsmooth harg
end DeGiorgi
