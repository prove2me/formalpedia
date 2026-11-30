-- Prove2me | solution 1 for holW_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:17.070755+00:00
-- url     : https://prove2.me/submissions/a2afd29e-84ad-46bc-8505-a28987748f9e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6a.hex_55.Thm_coefAng_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (s r : ℝ) : holW (fun z => G ((s : ℂ) * z)) k r = holW G k (s * r) := by
  simp only [holW, coefAng_scale]
