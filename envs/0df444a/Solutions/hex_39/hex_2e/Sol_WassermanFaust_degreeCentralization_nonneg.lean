-- Prove2me | solution 1 for WassermanFaust.degreeCentralization_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:09:35.683403+00:00
-- url     : https://prove2.me/submissions/9719b948-6884-4314-b800-60fba2826681

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] [Nonempty V] in
theorem solution : 0 ≤ degreeCentralization G := by
  unfold degreeCentralization; positivity
