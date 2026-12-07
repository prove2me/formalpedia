-- Prove2me | solution 2 for pow_domain_singleton_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:02.747572+00:00
-- url     : https://prove2.me/submissions/52698507-76fd-44d8-8399-18264a3b57f2

import Mathlib
import Definitions.hex_5a.hex_4a.Def_SimpleRbrFri_Core
set_option autoImplicit true
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]
theorem solution {F : Type*} [CommMonoid F] [DecidableEq F] (x : F) (m : ℕ) :
    (pow_domain {x} m).card = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
