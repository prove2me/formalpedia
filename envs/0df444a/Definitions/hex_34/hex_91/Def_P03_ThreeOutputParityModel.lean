-- Prove2me | Definitions.hex_34.hex_91.Def_P03_ThreeOutputParityModel
-- name    : P03_ThreeOutputParityModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:37:16.164627+00:00
-- url     : https://prove2.me/theorems/3491cb28-281e-5469-ba54-5373ceba4f58
-- title:
--   Three-bit column multiplicities and binary parity weights
-- statement:
--   The eight natural multiplicities z,a,b,c,d,e,f,g count columns in binary order 000 through 111. Each output mask selects columns by a Boolean dot product over the two-element field. The model includes the seven explicit weight sums and a construction with k copies of each nonzero type plus one extra copy of each unit column.
-- source:
--   Three-output parity column argument, a special case of the classical Griesmer bound. The proof uses incidence sums and an explicit construction.

import Std

namespace P13A.P03

/-- Counts of columns of each nonzero three-bit type, plus optional zero columns. -/
structure Columns where
  z : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat

def Columns.total (x : Columns) : Nat :=
  x.z + x.a + x.b + x.c + x.d + x.e + x.f + x.g

/-- The seven parity weights in mask order 001, 010, 011, 100, 101, 110, 111. -/
def Columns.meets (x : Columns) (m : Nat) : Prop :=
  m ≤ x.a + x.c + x.e + x.g ∧
  m ≤ x.b + x.c + x.f + x.g ∧
  m ≤ x.a + x.b + x.e + x.f ∧
  m ≤ x.d + x.e + x.f + x.g ∧
  m ≤ x.a + x.c + x.d + x.f ∧
  m ≤ x.b + x.c + x.d + x.e ∧
  m ≤ x.a + x.b + x.d + x.g

abbrev Bits := Bool × Bool × Bool

def dot (m t : Bits) : Bool :=
  ((m.1 && t.1) ^^ (m.2.1 && t.2.1)) ^^ (m.2.2 && t.2.2)

/-- In binary order the eight multiplicities are z, a, b, c, d, e, f, g. -/
def Columns.weight (x : Columns) (m : Bits) : Nat :=
  (if dot m (false,false,false) then x.z else 0) +
  (if dot m (false,false,true) then x.a else 0) +
  (if dot m (false,true,false) then x.b else 0) +
  (if dot m (false,true,true) then x.c else 0) +
  (if dot m (true,false,false) then x.d else 0) +
  (if dot m (true,false,true) then x.e else 0) +
  (if dot m (true,true,false) then x.f else 0) +
  (if dot m (true,true,true) then x.g else 0)

def Columns.parity (x : Columns) (n : Nat) : Prop :=
  ∀ m : Bits, m ≠ (false,false,false) → n ≤ x.weight m

def construction (k : Nat) : Columns := ⟨0,k+1,k+1,k,k+1,k,k,k⟩

def Statement : Prop :=
  (∀ x : Columns, ∀ n, x.parity n ↔ x.meets n) ∧
  (∀ k : Nat, (∀ x : Columns, x.parity (4*k+1) → 7*k+3 ≤ x.total) ∧
    (construction k).parity (4*k+1) ∧ (construction k).total = 7*k+3)

end P13A.P03


