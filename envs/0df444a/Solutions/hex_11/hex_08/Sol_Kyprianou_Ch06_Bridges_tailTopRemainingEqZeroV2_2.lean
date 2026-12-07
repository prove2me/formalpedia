-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailTopRemainingEqZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:56.888189+00:00
-- url     : https://prove2.me/submissions/a36bff4e-d77c-4067-9670-81dd5ad6b61e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (s : NNReal) :
    (⊤ : WithTop NNReal).untopD 0 - s = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
