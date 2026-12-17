-- Prove2me | Definitions.hex_34.hex_82.Def_Sublemma_Rem_mse_122690
-- name    : Sublemma_Rem_mse_122690
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:42.552818+00:00
-- url     : https://prove2.me/theorems/3482d9ee-0c79-53a5-bf5b-8cd212c211de
-- title:
--   Helpers for mse:122690
-- statement:
--   Lean definitions for Certificates for symmetric difference and its complement.
--
--   Source: https://math.stackexchange.com/questions/122690
-- source:
--   https://math.stackexchange.com/questions/122690

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Bits := List Bool

def verifies (L : Bits → Prop) (P : Polynomial ℕ) (V : Bits → Bits → Bool) : Prop :=
  ∀ x, L x ↔ ∃ w, w.length ≤ P.eval x.length ∧ V x w = true

def combine (A B : Bool → Bits → Bits → Bool)
    (answer : Bool) (x : Bits) (u v : Bits) (a b : Bool) : Bool :=
  ((a != b) == answer) && A a x u && B b x v

end Problem


