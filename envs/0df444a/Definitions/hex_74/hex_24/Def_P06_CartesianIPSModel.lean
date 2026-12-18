-- Prove2me | Definitions.hex_74.hex_24.Def_P06_CartesianIPSModel
-- name    : P06_CartesianIPSModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:59:44.842345+00:00
-- url     : https://prove2.me/theorems/74247fb7-7e44-5d36-967c-bb9dbb9e5340
-- title:
--   Cartesian source-slot polynomials
-- statement:
--   Over the ordinary polynomial ring of characteristic two, four original variables and nine distinct source slots form the Cartesian products of two inconsistent three-clause factors. Two explicit source polynomials give certificates with and without source-slot multiplication.
-- source:
--   P06 research archive, slot-linear versus nonlinear IPS; independently kernel-checked upper-bound component.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open MvPolynomial
noncomputable section
namespace CartesianSlots

abbrev Source := MvPolynomial (Fin 13) (ZMod 2)
abbrev Original := MvPolynomial (Fin 4) (ZMod 2)

def nonlinearCertificate : Source :=
  X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) +
    X 3 * (X 4 + X 7 + X 10) + (X 8 + X 9 + X 11 + X 12)

def linearCertificate : Source :=
  X 4 + X 2 * X 5 + X 6 + X 0 * X 7 +
    (X 0 * X 2) * X 8 + X 0 * X 9 + X 10 + X 2 * X 11 + X 12

def originalSlots (i : Fin 13) : Original :=
  match i.val with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => X 3
  | 4 => (1 + X 0) * (1 + X 2)
  | 5 => (1 + X 0) * (1 + X 3)
  | 6 => (1 + X 0) * (X 2 * X 3)
  | 7 => (1 + X 1) * (1 + X 2)
  | 8 => (1 + X 1) * (1 + X 3)
  | 9 => (1 + X 1) * (X 2 * X 3)
  | 10 => (X 0 * X 1) * (1 + X 2)
  | 11 => (X 0 * X 1) * (1 + X 3)
  | 12 => (X 0 * X 1) * (X 2 * X 3)
  | _ => 0

def zeroSlots (i : Fin 13) : Original :=
  match i.val with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => X 3
  | _ => 0

end CartesianSlots


