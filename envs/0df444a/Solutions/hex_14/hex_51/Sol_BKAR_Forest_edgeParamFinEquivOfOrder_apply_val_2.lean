-- Prove2me | solution 2 for BKAR.Forest.edgeParamFinEquivOfOrder_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.306873+00:00
-- url     : https://prove2.me/submissions/1c3274a4-6d1e-4f02-9a36-7f49aeffc93f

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
    (i : Fin order.length) :
    (F.edgeParamFinEquivOfOrder horder i).val = order.get i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold F.edgeParamFinEquivOfOrder; try unfold val; try unfold order.get; first | rfl | simp_all | ring | omega | grind | aesop)
