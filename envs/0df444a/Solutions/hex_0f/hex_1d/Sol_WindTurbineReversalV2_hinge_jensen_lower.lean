-- Prove2me | solution 1 for WindTurbineReversalV2.hinge_jensen_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:08:37.250641+00:00
-- url     : https://prove2.me/submissions/78721fa8-3925-43d6-8c4b-2816e10577ec

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_b4.hex_f1.Thm_WindTurbineReversalV2_ipos_le_of
import Theorems.hex_15.hex_9b.Thm_WindTurbineReversalV2_ipos_nonneg
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono
import Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub

open WindTurbineReversalV2

theorem solution (w v : Nat → Int) (n : Nat) (k : Int) (hw : ∀ i, i < n → 0 ≤ w i) :
    ipos (wSum w v n - totW w n * k) ≤ wSum w (fun i => ipos (v i - k)) n := by
  have h1 : 0 ≤ wSum w (fun i => ipos (v i - k)) n := by
    have h0 : wSum w (fun _ => (0 : Int)) n = 0 := by rw [wSum_const]; grind
    rw [← h0]
    exact wSum_mono w (fun _ => 0) (fun i => ipos (v i - k)) n hw (fun i _ => ipos_nonneg _)
  have h2 : wSum w v n - totW w n * k ≤ wSum w (fun i => ipos (v i - k)) n := by
    have heq : wSum w v n - totW w n * k = wSum w (fun i => v i - k) n := by
      rw [wSum_sub, wSum_const]
    rw [heq]
    apply wSum_mono w (fun i => v i - k) (fun i => ipos (v i - k)) n hw
    intro i _; dsimp only [ipos]; split <;> omega
  exact ipos_le_of h1 h2
