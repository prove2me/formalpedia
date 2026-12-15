-- Prove2me | solution 1 for YangMills.le_physicalRate_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:09:41.518767+00:00
-- url     : https://prove2.me/submissions/5352b9cf-29f8-470a-8f0e-2fc30690ea25

import Definitions.hex_96.hex_06.Def_YangMillsScaling_Defs
open Filter Topology
open YangMills

theorem solution {r a Δ : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Δ ≤ physicalRate r a ↔ r ≤ Real.exp (-a * Δ) := by
  unfold physicalRate gapOfContraction
  rw [le_div_iff₀ ha]
  constructor
  · intro h
    apply (Real.log_le_iff_le_exp hr).mp
    linarith
  · intro h
    have hlog : Real.log r ≤ -a * Δ :=
      (Real.log_le_iff_le_exp (x := r) (y := -a * Δ) hr).mpr h
    linarith
