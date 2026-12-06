-- Prove2me | Definitions.hex_b9.hex_7c.Def_SscHamCuts
-- name    : SscHamCuts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:53.149281+00:00
-- url     : https://prove2.me/theorems/b97c0b79-5ec5-59c9-bf15-b1ffcd87bdc3
-- title:
--   Rooted cuts and graph connectivity tables
-- statement:
--   A rooted Boolean cut is constant on the edges it respects. The connectivity table tests the union of a row relation and a column relation. Row relations can be supported on a smaller vertex type.

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

namespace Ssc.HamCuts

abbrev EdgeRelation (V : Type*) := V → V → Prop

def Connected {V : Type*} (root : V) (E : EdgeRelation V) : Prop :=
  ∀ v, Relation.EqvGen E root v

abbrev RootedCut {V : Type*} (root : V) := {f : V → Bool // f root = false}

def Respects {V : Type*} (f : V → Bool) (E : EdgeRelation V) : Prop :=
  ∀ x y, E x y → f x = f y

def joined {V : Type*} (E F : EdgeRelation V) : EdgeRelation V := fun x y => E x y ∨ F x y

noncomputable def flag (p : Prop) : ZMod 2 := by classical exact if p then 1 else 0

noncomputable def table {V R C : Type*} (root : V) (rows : R → EdgeRelation V)
    (columns : C → EdgeRelation V) : Matrix R C (ZMod 2) :=
  fun i j => flag (Connected root (joined (rows i) (columns j)))

noncomputable def cutIncidence {V R : Type*} (root : V) (rows : R → EdgeRelation V) :
    Matrix R (RootedCut root) (ZMod 2) := fun i f => flag (Respects f.val (rows i))

def embedRelation {V U : Type*} (p : U → V) (E : EdgeRelation U) : EdgeRelation V :=
  fun x y => ∃ a b, E a b ∧ p a = x ∧ p b = y

def restrictCut {V U : Type*} (p : U → V) (r : U) (f : RootedCut (p r)) : RootedCut r :=
  ⟨fun u => f.val (p u), f.property⟩

end Ssc.HamCuts


