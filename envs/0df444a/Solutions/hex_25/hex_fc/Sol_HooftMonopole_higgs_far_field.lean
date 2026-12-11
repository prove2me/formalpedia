-- Prove2me | solution 1 for HooftMonopole.higgs_far_field
-- status  : ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T15:18:29.789517+00:00
-- url     : https://prove2.me/submissions/fb0dc5ea-a55b-44fe-9b09-e2b7162a1203

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

theorem solution (e lam F : ℝ) (q w : ℝ → ℝ) (h : HooftMonopole.IsRadialMonopole e lam F q w) :
    Tendsto (fun x : HooftMonopole.Space =>
        HooftMonopole.hedgehogHiggs q x - (F / ‖x‖) • x)
      (cocompact HooftMonopole.Space) (𝓝 0) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := h.2.2.2.2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hev1 : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space, (1 : ℝ) ≤ ‖x‖ :=
    tendsto_norm_cocompact_atTop (E := HooftMonopole.Space) |>.eventually (eventually_ge_atTop 1)
  have hbd : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space,
      ‖HooftMonopole.hedgehogHiggs q x - (F / ‖x‖) • x‖ ≤
        C * Real.exp (-(κ * ‖x‖)) * ‖x‖ := by
    filter_upwards [hev1] with x hx
    have hr : 0 < ‖x‖ := by linarith
    have hsub : HooftMonopole.hedgehogHiggs q x - (F / ‖x‖) • x =
        (q ‖x‖ - F / ‖x‖) • x := by
      rw [HooftMonopole.hedgehogHiggs, ← sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : |q ‖x‖ - F / ‖x‖| ≤ C * Real.exp (-(κ * ‖x‖)) := (hb ‖x‖ hx).1
    calc |q ‖x‖ - F / ‖x‖| * ‖x‖ ≤ (C * Real.exp (-(κ * ‖x‖))) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hr)
      _ = C * Real.exp (-(κ * ‖x‖)) * ‖x‖ := by ring
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) hbd ?_
  have h1d : Tendsto (fun r : ℝ => C * (r * Real.exp (-(κ * r)))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-κ * r)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ
    have h' : Tendsto (fun r : ℝ => r * Real.exp (-κ * r)) atTop (𝓝 0) := by
      simpa using hbase
    simpa [mul_comm, mul_left_comm, mul_assoc] using h'.const_mul C
  have hcomp := h1d.comp (tendsto_norm_cocompact_atTop (E := HooftMonopole.Space))
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hcomp
