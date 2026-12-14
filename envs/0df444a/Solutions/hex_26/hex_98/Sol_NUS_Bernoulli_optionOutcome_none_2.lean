-- Prove2me | solution 2 for NUS.Bernoulli.optionOutcome_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:37.957838+00:00
-- url     : https://prove2.me/submissions/ddcb046c-e326-4322-b84b-24ceb63396c3

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {i : Type*} (b : Bool) (a : i → Bool) :
    optionOutcome b a none = b := by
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
  | (try unfold optionOutcome; try unfold none; first | rfl | ring | abel | norm_num | simp_all | grind)
