-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingSeptdecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:00.949213+00:00
-- url     : https://prove2.me/submissions/5e9b665a-773a-4bd8-aa7b-5f0f846e8cd3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i := by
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
