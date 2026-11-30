-- Prove2me | solution 2 for coefOf_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:41.028637+00:00
-- url     : https://prove2.me/submissions/2e44f2ff-ba24-4a4c-8d9c-73d6742ebd43

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (d e : ℂ) : coefOf k d - coefOf k e = coefOf k (d - e) := by
  simp only [coefOf, sub_re, sub_im, ofReal_sub]
  module
