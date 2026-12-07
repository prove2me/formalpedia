-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.normalized_laplace_deficit_from_cumulant_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:52:38.170533+00:00
-- url     : https://prove2.me/submissions/216a7cac-9645-4cd4-aee6-50fdc2444a14

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (x : Time) (hx : 0 < x) (φ : Time → Time) (v : ℝ)
    (hφ : Tendsto φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (hv : Tendsto (fun q : Time => (φ q : ℝ) / (q : ℝ)) (nhdsWithin (0 : Time) (Ioi 0)) (nhds v)) :
    Tendsto (fun q : Time =>
      (1 - Real.exp (-((φ q : ℝ) * (x : ℝ)))) /
      (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds v) := by
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let K := fun r : Time => (1 - Real.exp (-((r : ℝ) * (x : ℝ)))) / (r : ℝ)
  have hk : Tendsto K l (nhds (x : ℝ)) :=
    (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero x).2.2
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hL := (((hk.comp hφ).div hk hxR.ne').mul hv)
  rw [div_self hxR.ne',one_mul] at hL
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hφ.eventually self_mem_nhdsWithin] with q hq hφq
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < q from hq))
  have hφq' : (φ q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < φ q from hφq))
  have hd : 1 - Real.exp (-((q : ℝ) * (x : ℝ))) ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (mul_pos (by exact_mod_cast (show 0 < q from hq)) hxR)))
  dsimp [K]
  field_simp
