-- Prove2me | solution 1 for NetFeePlatform.InteropDominance.zeta_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:50:03.014273+00:00
-- url     : https://prove2.me/submissions/81cdcd8a-573d-4654-8e71-565f803db26d

import Mathlib
import Definitions.hex_93.hex_e9.Def_NetFeePlatform_Competition_Setting
import Definitions.hex_ee.hex_dc.Def_NetFeePlatform_InteropDominance_Zeta

set_option autoImplicit false
open Filter Topology
open NetFeePlatform.InteropDominance

theorem solution (γ lam : ℝ) :
    Filter.Tendsto (zeta γ lam) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  let l : Filter ℝ := nhdsWithin 1 (Set.Iio 1)
  have hn : Tendsto (fun n : ℝ => n) l (𝓝 1) := nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hden0 : Tendsto (fun n : ℝ => 1 - n) l (𝓝 0) := by
    simpa using (hconst.sub hn)
  have hdenpos : ∀ᶠ n : ℝ in l, 0 < 1 - n := by
    filter_upwards [self_mem_nhdsWithin] with n hnlt
    exact sub_pos.mpr hnlt
  have hden : Tendsto (fun n : ℝ => 1 - n) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, hdenpos⟩
  have hinv : Tendsto (fun n : ℝ => (1 - n)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hrecip : Tendsto (fun n : ℝ => 1 / (1 - n)) l atTop := by
    simpa only [one_div] using hinv
  have hratio : Tendsto (fun n : ℝ => n / (1 - n)) l atTop := by
    simpa only [div_eq_mul_inv] using
      (Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hn hinv)
  have hlog : Tendsto (fun n : ℝ => Real.log (n / (1 - n))) l atTop :=
    Real.tendsto_log_atTop.comp hratio
  have hone : Tendsto (fun n : ℝ => 1 / n) l (𝓝 1) := by
    simpa only [one_div, inv_one] using (hn.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  have hlinear : Continuous (fun n : ℝ => 2 * γ * (1 - lam) * (2 * n - 1)) := by
    fun_prop
  have hlinear_lim : Tendsto (fun n : ℝ => 2 * γ * (1 - lam) * (2 * n - 1)) l
      (𝓝 (2 * γ * (1 - lam) * (2 * (1 : ℝ) - 1))) :=
    (hlinear.tendsto 1).mono_left nhdsWithin_le_nhds
  change Tendsto (fun n : ℝ => Real.log (n / (1 - n)) + 1 / (1 - n) - 1 / n -
    2 * γ * (1 - lam) * (2 * n - 1)) l atTop
  simpa only [sub_eq_add_neg] using
    (((hlog.atTop_add_atTop hrecip).atTop_add hone.neg).atTop_add hlinear_lim.neg)
