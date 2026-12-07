-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingTripleSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:09.745997+00:00
-- url     : https://prove2.me/submissions/4b3cab1e-d3c4-4f7c-95e2-618d95abce71

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u : NNReal) :
    l.untopD 0 - s - t - u + 0 = l.untopD 0 - s - t - u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
