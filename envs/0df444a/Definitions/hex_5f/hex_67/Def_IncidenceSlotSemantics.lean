-- Prove2me | Definitions.hex_5f.hex_67.Def_IncidenceSlotSemantics
-- name    : IncidenceSlotSemantics
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:33:32.943179+00:00
-- url     : https://prove2.me/theorems/5f67c988-15d7-59cc-8088-627cfa2ca05d
-- title:
--   Two-state incidence source-slot semantics
-- statement:
--   Defines source-slot syntax, the concrete tensor encoding, its ordinary polynomial interpretation, and literal/clause-factor syntax.
-- source:
--   Incidence tree-DP source-slot bridge; public subtheorems encodeSlotExpr_native_polynomial and encodeSlotExpr_zero_slot_boolean.

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Self-contained two-state tensor operations needed for the source-slot
semantic bridge; this package has no dependency on another staging module. -/
namespace IncidenceIPS

open scoped BigOperators

variable {R : Type*} [CommRing R]

abbrev BasisIndex (V : Type*) := V → Bool
abbrev TensorState (V : Type*) := BasisIndex V → R

def localProductCoeff (z : R) (a b out : Bool) : R :=
  if a then
    if b then (if out then -1 else -z)
    else if out then 1 else 0
  else if b then
    if out then 1 else 0
  else if out then 0 else 1

def localRepresent (x : R) (a : Bool) : R :=
  if a then x else 1

def tensorAdd {V : Type*} (A B : TensorState (R := R) V) :
    TensorState (R := R) V := fun q => A q + B q

def tensorUnit {V : Type*} [Fintype V] [DecidableEq V] :
    TensorState (R := R) V := fun q => if q = fun _ => false then 1 else 0

def tensorVariableBasis {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    TensorState (R := R) V :=
  fun q => if q = Function.update (fun _ => false) v true then 1 else 0

def tensorLiteral {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (useU : Bool) : TensorState (R := R) V :=
  if useU then tensorVariableBasis v else tensorAdd tensorUnit (tensorVariableBasis v)

def tensorMultiply {V : Type*} [Fintype V] [DecidableEq V] (z : V → R)
    (A B : TensorState (R := R) V) : TensorState (R := R) V :=
  fun out =>
    ∑ a : BasisIndex V, ∑ b : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) * A a * B b

def tensorRepresent {V : Type*} [Fintype V] [DecidableEq V] (x : V → R)
    (A : TensorState (R := R) V) : R :=
  ∑ a : BasisIndex V, A a * ∏ i : V, localRepresent (x i) (a i)

end IncidenceIPS

namespace IncidenceTreeDP.SlotSemantics

open IncidenceIPS

variable {R : Type*} [CommRing R]

inductive SlotExpr (V : Type*) where
  | zero
  | unit
  | literal (v : V) (useU : Bool)
  | add (left right : SlotExpr V)
  | mul (left right : SlotExpr V)
  deriving DecidableEq

def encodeSlotExpr {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) : SlotExpr V → TensorState (R := R) V
  | .zero => fun _ => 0
  | .unit => tensorUnit (R := R)
  | .literal v useU => tensorLiteral (R := R) v useU
  | .add left right =>
      tensorAdd (encodeSlotExpr z left) (encodeSlotExpr z right)
  | .mul left right =>
      tensorMultiply z (encodeSlotExpr z left) (encodeSlotExpr z right)

def slotPolynomial {V : Type*} (x : V → R) : SlotExpr V → R
  | .zero => 0
  | .unit => 1
  | .literal v useU => if useU then x v else 1 + x v
  | .add left right => slotPolynomial x left + slotPolynomial x right
  | .mul left right => slotPolynomial x left * slotPolynomial x right

def literalProduct {V : Type*} (x : V → R) : List (V × Bool) → R
  | [] => 1
  | (v, useU) :: rest =>
      (if useU then x v else 1 + x v) * literalProduct x rest

def slotLiteralProduct {V : Type*} : List (V × Bool) → SlotExpr V
  | [] => .unit
  | (v, useU) :: rest =>
      .mul (.literal v useU) (slotLiteralProduct rest)

def slotClauseFactor {V : Type*} (lits : List (V × Bool)) : SlotExpr V :=
  .add .unit (slotLiteralProduct lits)

end IncidenceTreeDP.SlotSemantics


