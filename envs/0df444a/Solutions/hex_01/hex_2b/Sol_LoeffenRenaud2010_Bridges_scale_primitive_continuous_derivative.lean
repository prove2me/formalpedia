-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:40:12.623701+00:00
-- url     : https://prove2.me/submissions/9b37cdfc-a293-4830-9666-15b1b757f148

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hC : ContinuousOn W (Ici 0)) :
    ContinuousOn (LoeffenRenaud2010.integratedScale W) (Ici 0) ∧
      (∀ x > (0 : ℝ), HasDerivAt (LoeffenRenaud2010.integratedScale W) (W x) x) := by
  let I := LoeffenRenaud2010.integratedScale W
  have intW (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable W volume 0 b :=
    (hC.mono (show Icc 0 b ⊆ Ici 0 from fun _ h => h.1)).intervalIntegrable_of_Icc hb
  have contI (b : ℝ) (hb : 0 ≤ b) : ContinuousOn I (Icc 0 b) := by
    change ContinuousOn (fun y => ∫ z in (0 : ℝ)..y, W z) (Icc 0 b)
    simpa only [uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval'
      (intW b hb) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 b)
  constructor
  · intro x hx
    have hx0 : 0 ≤ x := hx
    have hb : 0 ≤ x+1 := by linarith
    have hj : Iio (x+1) ∈ 𝓝[Ici (0 : ℝ)] x := nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one x))
    change Tendsto I (𝓝[Ici (0 : ℝ)] x) (𝓝 (I x))
    rw [← nhdsWithin_inter_of_mem hj]
    exact (contI (x+1) hb x ⟨hx0,by linarith⟩).mono (fun a ha => ⟨ha.2,ha.1.le⟩)
  · intro x hx
    have hw : ContinuousOn W (Icc 0 (x+1)) := hC.mono Icc_subset_Ici_self
    have hxI : x ∈ Icc 0 (x+1) := ⟨hx.le,(lt_add_one x).le⟩
    have hn : Icc 0 (x+1) ∈ 𝓝 x := Icc_mem_nhds hx (lt_add_one x)
    exact intervalIntegral.integral_hasDerivAt_right (intW x hx.le)
      ⟨Icc 0 (x+1),hn,hw.aestronglyMeasurable measurableSet_Icc⟩ ((hw x hxI).continuousAt hn)
