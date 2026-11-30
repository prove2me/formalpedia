-- Prove2me | solution 1 for am_gm_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:09:21.160262+00:00
-- url     : https://prove2.me/submissions/ff5363ee-9aef-4272-871e-1389a2fd459a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {x y t : ℝ} (ht : 0 < t) : x * y ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by
  have key : (t * x ^ 2 + y ^ 2 / t) / 2 - x * y = (t * x - y) ^ 2 / (2 * t) := by
    field_simp; ring
  have : 0 ≤ (t * x - y) ^ 2 / (2 * t) := by positivity
  linarith
