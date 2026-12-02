-- Prove2me | solution 1 for Besicovitch.ball_disjoint_of_le_setEDist_toReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:52.558429+00:00
-- url     : https://prove2.me/submissions/c3304e63-013a-4393-8040-206fe0bab8fc

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Theorems.hex_d4.hex_7a.Thm_Besicovitch_setEDist_toReal_le_dist

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution {Y : Type*} [PseudoMetricSpace Y]
    {u v : Set Y} (hu : u.Nonempty) (hv : v.Nonempty) {x : Y} (hx : x ∈ u)
    {r : ℝ} (hr : r ≤ (setEDist u v).toReal) : Disjoint (Metric.ball x r) v := by
  rw [Set.disjoint_left]
  intro y hy hyMem
  have hlower := setEDist_toReal_le_dist hu hv hx hyMem
  rw [Metric.mem_ball'] at hy
  exact (not_lt_of_ge hlower) (hy.trans_le hr)
end Besicovitch
