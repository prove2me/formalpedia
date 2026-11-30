-- Prove2me | solution 1 for cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:17:02.969186+00:00
-- url     : https://prove2.me/submissions/4ac077d0-a037-4f79-abb2-11e25f58f2a6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {X Y : ℂ → ℝ} (hX : MemLp X 2 (volume.restrict (ball (0 : ℂ) 1))) (hY : MemLp Y 2 (volume.restrict (ball (0 : ℂ) 1))) {bx bY : ℝ}
    (hbx0 : 0 ≤ bx) (hbY0 : 0 ≤ bY)
    (hbx : ∫ x in ball (0 : ℂ) 1, X x ^ 2 ≤ bx ^ 2) (hbY : ∫ x in ball (0 : ℂ) 1, Y x ^ 2 ≤ bY ^ 2) :
    |∫ x in ball (0 : ℂ) 1, X x * Y x| ≤ bx * bY := by
  refine (abs_integral_mul_le_sqrt hX hY).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hbx0)
  · rw [show bx = √(bx ^ 2) by rw [Real.sqrt_sq hbx0]]; exact Real.sqrt_le_sqrt hbx
  · rw [show bY = √(bY ^ 2) by rw [Real.sqrt_sq hbY0]]; exact Real.sqrt_le_sqrt hbY
