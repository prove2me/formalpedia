-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.deficit_bounded_by_actual_ruin_jump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:25:37.259859+00:00
-- url     : https://prove2.me/submissions/c63bc7ca-eb74-40e3-aacc-906d90d55aa6

import Theorems.hex_f0.hex_0a.Thm_LoeffenRenaud2010_Bridges_left_reserve_nonnegative_before_original_ruin
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (t : ℝ≥0) (ht : 0 < t) (hR : (t : ℝ≥0∞) = ruinTime X x D w) :
      -LoeffenRenaud2010.terminalSurplus X x D w ≤
        Function.leftLim (fun u => X.X u w) t - X.X t w := by
  let l := Function.leftLim (fun u => X.X u w) t
  have hX : Tendsto (fun u => X.X u w) (𝓝[<] t) (𝓝 l) :=
    tendsto_leftLim_of_tendsto (X.leftLim w t ht)
  have hDl : Tendsto (fun u => D u w) (𝓝[<] t) (𝓝 (D t w)) :=
    (hD.1.1.2.2.1 w t).tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hLim : Tendsto (fun u => riskProcess X x D u w) (𝓝[<] t) (𝓝 (x+l-D t w)) :=
    (tendsto_const_nhds.add hX).sub hDl
  have hLeft := LoeffenRenaud2010.Bridges.left_reserve_nonnegative_before_original_ruin
    X x D w t (x+l-D t w) ht hLim hR.le
  unfold LoeffenRenaud2010.terminalSurplus
  rw [← hR]
  simp only [ENNReal.toNNReal_coe]
  rw [hD.2 w t ht hR]
  change -(x + X.X t w - D t w) ≤ l - X.X t w
  linarith
