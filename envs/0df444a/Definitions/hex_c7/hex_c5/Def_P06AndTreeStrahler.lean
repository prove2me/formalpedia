-- Prove2me | Definitions.hex_c7.hex_c5.Def_P06AndTreeStrahler
-- name    : P06AndTreeStrahler
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T22:30:48.915645+00:00
-- url     : https://prove2.me/theorems/c7c5c2cf-7090-5069-984f-dbbc5ad43290
-- title:
--   Standard binary AND-tree IPS encoding and joint source degree
-- statement:
--   Defines finite binary tree shapes, address-indexed variables, the three AND constraints, leaf and root units, Boolean axioms, IPS source identities, and Strahler number. The joint polynomial total degree is measured before substitution. Invalid-address generators are zero.
-- source:
--   P06 research log, event P06:v3:20261204T124945Z:01, dated 2026-12-04; original record is in the project private archive.

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace AndTreeIPS

inductive Tree where
  | leaf : Tree
  | branch : Tree → Tree → Tree
  deriving DecidableEq

def strahler : Tree → ℕ
  | .leaf => 1
  | .branch l r =>
      let a := strahler l
      let b := strahler r
      if a = b then a + 1 else max a b

abbrev Address := List Bool

def subtree : Tree → Address → Option Tree
  | t, [] => some t
  | .leaf, _ :: _ => none
  | .branch l _, false :: p => subtree l p
  | .branch _ r, true :: p => subtree r p

inductive Port where
  | leaf (p : Address)
  | root
  | forward (p : Address)
  | left (p : Address)
  | right (p : Address)
  | boolean (p : Address)
  deriving DecidableEq

abbrev SourceIndex := Address ⊕ Port

variable {R : Type} [CommRing R]

open MvPolynomial

noncomputable def generator (t : Tree) : Port → MvPolynomial Address R
  | .root => X []
  | .leaf p =>
      match subtree t p with
      | some .leaf => 1 - X p
      | _ => 0
  | .forward p =>
      match subtree t p with
      | some (.branch _ _) => X (p ++ [false]) * X (p ++ [true]) * (1 - X p)
      | _ => 0
  | .left p =>
      match subtree t p with
      | some (.branch _ _) => X p * (1 - X (p ++ [false]))
      | _ => 0
  | .right p =>
      match subtree t p with
      | some (.branch _ _) => X p * (1 - X (p ++ [true]))
      | _ => 0
  | .boolean p =>
      if (subtree t p).isSome then X p * X p - X p else 0

noncomputable def sourceZero : SourceIndex → MvPolynomial Address R
  | .inl p => X p
  | .inr _ => 0

noncomputable def sourceGenerators (t : Tree) : SourceIndex → MvPolynomial Address R
  | .inl p => X p
  | .inr q => generator t q

def isCertificate (t : Tree) (c : MvPolynomial SourceIndex R) : Prop :=
  eval₂ C sourceZero c = 0 ∧ eval₂ C (sourceGenerators t) c = 1

def exactStrahlerDegree (t : Tree) : Prop :=
  (∃ c : MvPolynomial SourceIndex R, isCertificate t c ∧ c.totalDegree ≤ strahler t) ∧
    ∀ c : MvPolynomial SourceIndex R, isCertificate t c → strahler t ≤ c.totalDegree

end AndTreeIPS


