-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingUndecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:01:35.850694+00:00
-- url     : https://prove2.me/submissions/49d5f2d0-3912-4d72-908d-6851b7a79efe

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c := by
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
