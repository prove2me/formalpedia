-- Prove2me | solution 1 for WindTurbineReversalV2.scarf_second_moment_hinge_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:09:27.528707+00:00
-- url     : https://prove2.me/submissions/9fe26a9e-ed10-4084-8cae-11113521ac25

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_0f.hex_1d.Thm_WindTurbineReversalV2_hinge_jensen_lower
import Theorems.hex_95.hex_0b.Thm_WindTurbineReversalV2_iabs_sq
import Theorems.hex_8c.hex_5b.Thm_WindTurbineReversalV2_two_ipos_eq
import Theorems.hex_d3.hex_8d.Thm_WindTurbineReversalV2_wSum_add
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_6a.hex_0b.Thm_WindTurbineReversalV2_wSum_quad_expand
import Theorems.hex_4b.hex_76.Thm_WindTurbineReversalV2_wSum_scale
import Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub
import Theorems.hex_97.hex_11.Thm_WindTurbineReversalV2_weighted_cauchy_schwarz

open WindTurbineReversalV2

theorem solution (w v : Nat → Int) (n : Nat) (k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    0 ≤ wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k) ∧
    4 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) *
        (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
    4 * iabs (wSum w v n - totW w n * k) *
        (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) ≤
    totW w n * wSum w (fun i => v i * v i) n - wSum w v n * wSum w v n := by
  have hj := hinge_jensen_lower w v n k hw
  constructor
  · omega
  · have h2Ek : 2 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
        iabs (wSum w v n - totW w n * k) = wSum w (fun i => iabs (v i - k)) n := by
      have hsum2 : 2 * wSum w (fun i => ipos (v i - k)) n =
          wSum w (fun i => v i - k) n + wSum w (fun i => iabs (v i - k)) n := by
        rw [← wSum_scale, ← wSum_add]
        have hfun : (fun i => 2 * ipos (v i - k)) = (fun i => (v i - k) + iabs (v i - k)) :=
          funext (fun i => two_ipos_eq (v i - k))
        rw [hfun]
      have hlin : wSum w (fun i => v i - k) n = wSum w v n - totW w n * k := by
        rw [wSum_sub, wSum_const]
      have hmk := two_ipos_eq (wSum w v n - totW w n * k)
      omega
    have hcs := weighted_cauchy_schwarz w (fun i => iabs (v i - k)) n hw
    have hsq_eq : wSum w (fun i => iabs (v i - k) * iabs (v i - k)) n =
        wSum w (fun i => (v i - k) * (v i - k)) n := by
      have hfun : (fun i => iabs (v i - k) * iabs (v i - k)) = (fun i => (v i - k) * (v i - k)) :=
        funext (fun i => iabs_sq (v i - k))
      rw [hfun]
    have hexp := wSum_quad_expand w v k n
    have hvar_id : totW w n * wSum w (fun i => (v i - k) * (v i - k)) n =
        (totW w n * wSum w (fun i => v i * v i) n - wSum w v n * wSum w v n) +
        (wSum w v n - totW w n * k) * (wSum w v n - totW w n * k) := by
      rw [hexp]; grind
    rw [hsq_eq, hvar_id, ← h2Ek] at hcs
    have habs2 : iabs (wSum w v n - totW w n * k) * iabs (wSum w v n - totW w n * k) =
        (wSum w v n - totW w n * k) * (wSum w v n - totW w n * k) := iabs_sq _
    have hid :
        (2 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
          iabs (wSum w v n - totW w n * k)) *
        (2 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
          iabs (wSum w v n - totW w n * k)) =
        4 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) *
            (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
        4 * iabs (wSum w v n - totW w n * k) *
            (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
        iabs (wSum w v n - totW w n * k) * iabs (wSum w v n - totW w n * k) := by
      grind
    omega
