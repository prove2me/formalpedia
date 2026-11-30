-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.segment_ne_zero_of_norm_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:06.468872+00:00
-- url     : https://prove2.me/submissions/62280c47-fa54-49a3-a9cf-bf5f3425fd26

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy

set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
theorem _root_.solution
    {v w : Fin p → Real} {m : Real}
    (hm : m ≤ ‖v‖) (hclose : ‖w - v‖ < m)
    (t : Set.Icc (0 : Real) 1) :
    (1 - t.1) • v + t.1 • w ≠ 0 := by
  intro hzero
  have hbase : (1 - t.1) • v = -t.1 • w := by
    calc
      (1 - t.1) • v = (1 - t.1) • v + t.1 • w - t.1 • w := by module
      _ = -t.1 • w := by rw [hzero]; module
  have hrewrite : v = -t.1 • (w - v) := by
    calc
      v = (1 - t.1) • v + t.1 • v := by module
      _ = -t.1 • w + t.1 • v := by rw [hbase]
      _ = -t.1 • (w - v) := by module
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2
  have hvle : ‖v‖ ≤ ‖w - v‖ := by
    calc
      ‖v‖ = ‖-t.1 • (w - v)‖ := congrArg norm hrewrite
      _ = t.1 * ‖w - v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
      _ ≤ ‖w - v‖ := mul_le_of_le_one_left (norm_nonneg _) ht1
  exact (not_lt_of_ge (le_trans hm hvle)) hclose
end NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
