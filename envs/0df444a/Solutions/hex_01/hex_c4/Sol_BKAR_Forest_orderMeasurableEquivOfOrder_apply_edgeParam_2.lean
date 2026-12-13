-- Prove2me | solution 2 for BKAR.Forest.orderMeasurableEquivOfOrder_apply_edgeParam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:27.006491+00:00
-- url     : https://prove2.me/submissions/d84b1fdc-78f8-4771-b8cb-6eb8a9fb5efb

import Mathlib
import Definitions.hex_fc.hex_79.Def_BKAR_CubePartition_SimplexSector_Singleton
import Definitions.hex_79.hex_b9.Def_BKAR_CubePartition_SimplexSector_Equiv
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (F : Forest V) {order : List (Edge V)} (horder : order ∈ F.edgeOrders)
    (u : F.EdgeParam → ℝ) (i : Fin order.length) :
    F.orderMeasurableEquivOfOrder horder u i =
      u (F.edgeParamFinEquivOfOrder horder i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold F.orderMeasurableEquivOfOrder; try unfold F.edgeParamFinEquivOfOrder; first | fun_prop | continuity | measurability | simp_all | aesop)
