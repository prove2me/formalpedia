-- Prove2me | Definitions.hex_c5.hex_f7.Def_P06_HornAffineHullModel
-- name    : P06_HornAffineHullModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:18:30.884939+00:00
-- url     : https://prove2.me/theorems/c5f737eb-0524-541a-bfc7-3e837fa68a5f
-- title:
--   Meet-closed Boolean relations, fixed coordinates and equality classes
-- statement:
--   Rows on a finite coordinate type I are functions I → ZMod 2. Pointwise multiplication is Boolean meet. Coordinates i and j are in the same class when every row of the relation has equal values at i and j. A coordinate varies if two rows differ there. The class sum at i adds, in F₂, the coefficients of all coordinates in its class. A compatible row respects every fixed coordinate value and every global coordinate equality.
-- source:
--   Lean formalization of the structural claim in the first two proof paragraphs of P06:v3:20261218T102545Z:01 (parent f3cf3026c5e70f889518a81c22ef7427a63a92db; 3b965bd3.json SHA-256 f8cfed7a97333479d9745a304449d23f1e5ecc33ca8dfb0b0ea2e9327701db4d). The proof here isolates class indicators in the direction space using meet closure.

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi

namespace MeetHull

abbrev Bit := ZMod 2
abbrev Row (ι : Type*) := ι → Bit

variable {ι : Type*}

def MeetClosed (S : Set (Row ι)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

def Same (S : Set (Row ι)) (i j : ι) : Prop := ∀ x ∈ S, x i = x j

def Varies (S : Set (Row ι)) (i : ι) : Prop := ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i

def Compatible (S : Set (Row ι)) (x : Row ι) : Prop :=
  (∀ (i : ι) (b : Bit), (∀ y ∈ S, y i = b) → x i = b) ∧
  (∀ i j, Same S i j → x i = x j)

variable [Fintype ι]

def parity (a x : Row ι) : Bit := ∑ i, a i * x i

noncomputable def classSum (S : Set (Row ι)) (a : Row ι) (i : ι) : Bit := by
  classical
  exact ∑ j, if Same S i j then a j else 0

def Statement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (S : Set (Row ι)), S.Nonempty → MeetClosed S →
    (∀ x : Row ι, x ∈ affineSpan Bit S ↔ Compatible S x) ∧
    (∀ a : Row ι, (∃ b : Bit, ∀ x ∈ S, parity a x = b) ↔
      ∀ i, Varies S i → classSum S a i = 0)

end MeetHull


