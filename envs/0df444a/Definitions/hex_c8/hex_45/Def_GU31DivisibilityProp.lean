-- Prove2me | Definitions.hex_c8.hex_45.Def_GU31DivisibilityProp
-- name    : GU31DivisibilityProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:00:38.309833+00:00
-- url     : https://prove2.me/theorems/c845068e-7339-5324-be03-0cba83536d6b
-- title:
--   GU(3,1) Non-Ordinary Divisibility Condition
-- statement:
--   For GU(3,1) Klingen Eisenstein data over a commutative ring R, vanishing of the constant term implies presence of a non-ordinary branch.

import Mathlib

structure GU31FamilyData (R : Type*) [CommRing R] where
  weight : Int
  level : Nat
  has_non_ordinary_branch : Prop

structure KlingenEisensteinData (R : Type*) [CommRing R] where
  family : GU31FamilyData R
  congruence_prime : Nat
  constant_term_vanishes : Prop

def GU31DivisibilityProp {R : Type*} [CommRing R]
    (K : KlingenEisensteinData R) : Prop :=
  K.constant_term_vanishes -> K.family.has_non_ordinary_branch


