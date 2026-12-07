-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroAddDoubleSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:10.804095+00:00
-- url     : https://prove2.me/submissions/6f5a09b5-420f-45c7-89d1-6cbd6c998015

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t : NNReal) :
    0 + (l.untopD 0 - s - t) = l.untopD 0 - s - t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
