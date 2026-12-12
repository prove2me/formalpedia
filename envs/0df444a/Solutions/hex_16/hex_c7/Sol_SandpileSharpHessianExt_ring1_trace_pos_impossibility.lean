-- Prove2me | solution 1 for SandpileSharpHessianExt.ring1_trace_pos_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:17:17.725077+00:00
-- url     : https://prove2.me/submissions/1e3b3b2d-7cd3-4c9a-9075-5b0362e3266c

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_0b.hex_81.Thm_SandpileSharpHessianExt_pos_of_gt_zero_two_S

open SandpileSharpHessianExt

theorem solution
    (S α β γ b1 b2 : Int) (hS : 1 ≤ S) (htr : 0 < α + γ)
    (g : Int × Int → Int)
    (hg0 : g (0, 0) = 0)
    (hsup0 : discLap2D g (0, 0) ≤ 0)
    (hlb_r1 : ∀ p : Int × Int, p.1 * p.1 + p.2 * p.2 = 1 →
      quadForm2D α β γ b1 b2 p ≤ 2 * S * g p) :
    False := by
  have h10 := hlb_r1 (1, 0) (by decide)
  have hm10 := hlb_r1 (-1, 0) (by decide)
  have h01 := hlb_r1 (0, 1) (by decide)
  have h0m1 := hlb_r1 (0, -1) (by decide)
  dsimp only [quadForm2D] at h10 hm10 h01 h0m1
  dsimp only [discLap2D] at hsup0
  have hsup0' : g (1, 0) + g (-1, 0) + g (0, 1) + g (0, -1) - 4 * g (0, 0) ≤ 0 := hsup0
  have hsum_pos : 0 < 2 * S * (g (1, 0) + g (-1, 0) + g (0, 1) + g (0, -1)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  have hsum_ge1 : 1 ≤ g (1, 0) + g (-1, 0) + g (0, 1) + g (0, -1) :=
    pos_of_gt_zero_two_S hS hsum_pos
  omega
