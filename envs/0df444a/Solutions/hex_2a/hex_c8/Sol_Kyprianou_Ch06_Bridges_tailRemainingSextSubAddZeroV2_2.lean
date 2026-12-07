-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSextSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:37.714308+00:00
-- url     : https://prove2.me/submissions/56f28196-ef4b-436f-9a30-aa4e55ab8bd9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x : NNReal) :
    l.untopD 0 - s - t - u - v - w - x + 0 = l.untopD 0 - s - t - u - v - w - x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
