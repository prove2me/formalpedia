-- Prove2me | solution 1 for coefOf_sub
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:04:18.180772+00:00
-- url     : https://prove2.me/submissions/82a4dfaa-6067-47bf-abe3-6e6256d06f59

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

theorem solution (d e : ℂ) : coefOf k d - coefOf k e = coefOf k (d - e) := by
  simp only [coefOf, Complex.sub_re, Complex.sub_im, Complex.ofReal_sub, sub_smul]
  abel
