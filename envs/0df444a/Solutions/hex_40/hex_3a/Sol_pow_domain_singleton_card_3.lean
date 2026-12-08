-- Prove2me | solution 3 for pow_domain_singleton_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:02:40.641135+00:00
-- url     : https://prove2.me/submissions/a7f8ab73-a521-438a-a069-718daa0732ba

import Mathlib
import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
set_option autoImplicit true
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution {F : Type*} [CommMonoid F] [DecidableEq F] (x : F) (m : ℕ) :
    (pow_domain {x} m).card = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pow_domain; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
