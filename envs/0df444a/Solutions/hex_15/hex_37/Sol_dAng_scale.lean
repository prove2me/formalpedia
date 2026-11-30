-- Prove2me | solution 1 for dAng_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:23.558158+00:00
-- url     : https://prove2.me/submissions/01d37fbc-91d9-4201-b981-ff7cb233a1db

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7c.hex_c4.Thm_deriv_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (s r θ : ℝ) : dAng (fun z => G ((s : ℂ) * z)) r θ = dAng G (s * r) θ := by
  simp only [dAng, deriv_scale]
  push_cast
  ring_nf
