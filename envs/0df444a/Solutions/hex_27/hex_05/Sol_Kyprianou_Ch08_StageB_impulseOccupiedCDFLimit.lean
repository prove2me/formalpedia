-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulseOccupiedCDFLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:56.302564+00:00
-- url     : https://prove2.me/submissions/74427048-89e8-45e7-9266-3d3d6d1810d3

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Set Filter
open scoped Topology

private theorem right_slopes (V : ℝ → ℝ) (a s : ℝ)
    (hV : HasDerivWithinAt V s (Ici a) a)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => (V (a+d n)-V a) / d n) atTop (𝓝 s) := by
  have h : Tendsto (fun n => a + d n) atTop (𝓝[Ici a \ {a}] a) := by
    apply tendsto_inf.mpr
    refine ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using tendsto_const_nhds.add hzero
    · exact Eventually.of_forall fun n =>
        ⟨le_add_of_nonneg_right (hd n).le, by simpa using (hd n).ne'⟩
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hV).comp h
  simpa only [Function.comp_def, slope, add_sub_cancel_left, smul_eq_mul, vsub_eq_sub, div_eq_inv_mul] using hs

/-- At a nonsingular upper barrier, the geometric delayed potential CDF
converges to its derivative-normalized expression. -/
theorem solution (W J : ℝ → ℝ) (x a y s : ℝ) (hs : 0 < s)
    (hW : HasDerivWithinAt W s (Ici a) a)
    (hJ : HasDerivWithinAt J (W y) (Ici y) y)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, W a < W (a+d n)) ∧
    Tendsto (fun n => W (a-x) * ((J (y+d n)-J y) / (W (a+d n)-W a)) - J (max (y-x) 0))
      atTop (𝓝 (W (a-x) * (W y / s) - J (max (y-x) 0))) := by
  have hden := right_slopes W a s hW d hd hzero
  have hnum := right_slopes J y (W y) hJ d hd hzero
  have hpos : ∀ᶠ n : ℕ in atTop, W a < W (a+d n) := by
    filter_upwards [(tendsto_order.mp hden).1 0 hs] with n hn
    exact sub_pos.mp ((div_pos_iff_of_pos_right (hd n)).mp hn)
  refine ⟨hpos, ?_⟩
  have hh := ((tendsto_const_nhds (x := W (a-x))).mul (hnum.div hden hs.ne')).sub
    (tendsto_const_nhds (x := J (max (y-x) 0)))
  refine hh.congr' ?_
  filter_upwards [hpos] with n hn
  change W (a-x) * (((J (y + d n) - J y) / d n) / ((W (a + d n) - W a) / d n)) - _ = _
  rw [div_div_div_cancel_right₀ (hd n).ne']
