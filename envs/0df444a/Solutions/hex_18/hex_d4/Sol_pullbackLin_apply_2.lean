-- Prove2me | solution 2 for pullbackLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:21.105349+00:00
-- url     : https://prove2.me/submissions/1870ae01-4473-4443-8afa-da9ba13e9b18

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem solution (Ω : Set ℂ) (Φ : ℂ → ℂ) (u : ℂ → ℝ) :
    pullbackLin Ω Φ u = Ω.indicator (fun z => u (Φ z)) := by 
  rfl
