-- Prove2me | solution 2 for TwoDegenerateGraphs.binaryPinskerGap_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:13.792394+00:00
-- url     : https://prove2.me/submissions/fac5657a-186e-4d89-8678-c08fca94d926

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
theorem solution : Continuous binaryPinskerGap := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold binaryPinskerGap; first | fun_prop | continuity | measurability | simp_all | aesop)
