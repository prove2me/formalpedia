-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingSextSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:19.288284+00:00
-- url     : https://prove2.me/submissions/59756b21-47aa-4ede-a3b0-93be557a355c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x : NNReal) :
    l.untopD 0 - s - t - u - v - w - x + 0 = l.untopD 0 - s - t - u - v - w - x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold l.untopD; first | rfl | ring | abel | norm_num | simp_all | grind)
