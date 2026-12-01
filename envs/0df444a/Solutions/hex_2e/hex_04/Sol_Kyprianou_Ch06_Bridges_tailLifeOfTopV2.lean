-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailLifeOfTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:31:07.182758+00:00
-- url     : https://prove2.me/submissions/8a6e1853-34ac-49ad-8eed-d7b861d2d52e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (life : WithTop NNReal) (s : NNReal)
    (h : life = ⊤) :
    (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = ⊤ := by
  simp [h]
