-- Prove2me | solution 2 for NUS.Bernoulli.optionOutcome_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:56.598242+00:00
-- url     : https://prove2.me/submissions/a4f94414-bb42-4f79-a830-4680955a3f61

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {i : Type*} (b : Bool) (a : i → Bool) (t : i) :
    optionOutcome b a (some t) = a t := by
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
  | (try unfold optionOutcome; try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
