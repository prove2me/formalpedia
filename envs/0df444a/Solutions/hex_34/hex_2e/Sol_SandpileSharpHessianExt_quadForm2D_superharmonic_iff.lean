-- Prove2me | solution 1 for SandpileSharpHessianExt.quadForm2D_superharmonic_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:16:33.232528+00:00
-- url     : https://prove2.me/submissions/8589f183-00f5-4cdd-b3fe-182e906ddb0b

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_5c.hex_8b.Thm_SandpileSharpHessianExt_discLap2D_quadForm_exact

open SandpileSharpHessianExt

theorem solution (α β γ b1 b2 : Int) :
    (∀ p : Int × Int, discLap2D (quadForm2D α β γ b1 b2) p ≤ 0) ↔ α + γ ≤ 0 := by
  constructor
  · intro h
    have h0 := h (0, 0)
    rw [discLap2D_quadForm_exact] at h0
    omega
  · intro h p
    rw [discLap2D_quadForm_exact]
    omega
