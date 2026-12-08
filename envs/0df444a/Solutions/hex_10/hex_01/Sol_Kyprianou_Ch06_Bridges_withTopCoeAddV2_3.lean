-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:30.611099+00:00
-- url     : https://prove2.me/submissions/07548c84-18c4-4af1-aa84-f163a5cb41bd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (s t : NNReal) :
    ((s + t : NNReal) : WithTop NNReal) = (s : WithTop NNReal) + (t : WithTop NNReal) := by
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
