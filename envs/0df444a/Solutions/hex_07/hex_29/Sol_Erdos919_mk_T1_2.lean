-- Prove2me | solution 2 for Erdos919.mk_T1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:16:06.448074+00:00
-- url     : https://prove2.me/submissions/70e845d1-74e9-49b8-afaf-fca4724d5dc6

module
public import Mathlib
public import Definitions.hex_36.hex_17.Def_Erdos919Palomar_Solution
set_option autoImplicit false
@[expose] public section
public section
universe u
open Cardinal Ordinal Set SimpleGraph
open Erdos919
noncomputable section
theorem solution : #T1.{u} = ℵ₁ := by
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
