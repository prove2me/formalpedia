-- Prove2me | solution 1 for ProphetLDP.corollary_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:42:55.672499+00:00
-- url     : https://prove2.me/submissions/358a0c19-6223-4fc0-8bf9-2a8b2a5b47e7

import Theorems.hex_16.hex_69.Thm_ProphetLDP_theorem_5_1

open MeasureTheory Filter Topology ProphetLDP
open scoped NNReal ENNReal

theorem solution (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => ratioInf n (W (Real.log (γ * n))) V) atTop
      (𝓝 (ENNReal.ofReal (γ / (γ + 1)))) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := γ)).div
    ((tendsto_const_nhds (x := γ+1)).sub hinv) (by simpa using (by linarith : γ+1 ≠ 0))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (γ / (γ+1-(n:ℝ)⁻¹))) atTop (𝓝 (ENNReal.ofReal (γ/(γ+1)))) := by
    simpa [Function.comp_def,Pi.div_apply] using (ENNReal.continuous_ofReal.tendsto _).comp hl
  apply hlim.congr'
  have hg : Tendsto (fun n : ℕ => γ*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hγ
  filter_upwards [hg.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hprod hn
  rw [theorem_5_1 _ (Real.log_nonneg hprod) n hn,Real.exp_log (zero_lt_one.trans_le hprod)]
  congr 1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  <;> ring
