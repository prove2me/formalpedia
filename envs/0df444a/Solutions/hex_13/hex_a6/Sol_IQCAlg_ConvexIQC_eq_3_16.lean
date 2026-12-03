-- Prove2me | solution 1 for IQCAlg.ConvexIQC.eq_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:51:46.459057+00:00
-- url     : https://prove2.me/submissions/f7bd7fa3-adc7-4e3d-951a-740c09c3eeeb

import Definitions.hex_37.hex_88.Def_IQCAlg_ConvexIQC_Setting
import Theorems.hex_8c.hex_b2.Thm_IQCAlg_ConvexIQC_eq_3_18

open scoped InnerProductSpace
open IQCAlg.ConvexIQC

-- Conditional reduction to the platform's still-Open off-by-one estimate.
theorem solution {d : ℕ} (f : E d → ℝ) (m L : ℝ) (hf : InSmL f m L) (ys : E d)
    (h0 : gradient f ys = 0) :
    ∀ (y : ℕ → E d) (k : ℕ), 0 ≤ qTerm f ys m L (y k) := by
  intro y k
  have h := IQCAlg.ConvexIQC.eq_3_18 f m L hf ys h0
    (fun n => if n = 0 then y k else ys) 0
  simpa [pTerm, ut, yt, qTerm, gFun, gGrad, h0] using h
