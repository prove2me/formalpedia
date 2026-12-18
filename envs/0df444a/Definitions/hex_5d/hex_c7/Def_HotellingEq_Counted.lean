-- Prove2me | Definitions.hex_5d.hex_c7.Def_HotellingEq_Counted
-- name    : HotellingEq_Counted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:51.131481+00:00
-- url     : https://prove2.me/theorems/5dc73d46-7b64-5b6c-bd27-bff2a78022f9
-- title:
--   The unit-cost model: programs with a step count
-- statement:
--   A program is a value of Counted α: its result and its number of unit-cost steps. Primitive steps (cost 1 each): one real addition, subtraction, multiplication, division, comparison or equality test, one oracle query, one read of a stored table entry. Loops run over explicit lists, a filled table is paid cell by cell, and an insertion sort pays every comparison. This is the paper's model of computation, where elementary operations on reals and oracle queries take unit time (PDF pp. 2, 4, 6, 15).
-- source:
--   arXiv:2412.12523v2, §1.3 model of computation

import Mathlib

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-!
# The unit-cost real model (PDF pp. 2, 4, 6, 15)

The paper counts elementary operations on reals at unit cost ("such as the Blum-Shub-Smale
model") and oracle queries at unit cost.  We model a program as a value of `Counted α`: the
result together with the number of unit-cost steps spent.  Programs are built only from the
primitives below (one arithmetic operation, one comparison, one oracle query, one table read:
cost `1` each), from `pure` (free), and from bounded loops over explicit lists.  A filled table
is paid for cell by cell (`tabulate`) and each later read costs `1` (`lookup`).
-/

/-- A computation with its unit-cost step count. -/
structure Counted (α : Type) where
  /-- The result. -/
  val : α
  /-- The number of unit-cost steps spent. -/
  cost : ℕ

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- Spend `n` unit steps (bookkeeping of a fixed number of elementary operations). -/
def charge (n : ℕ) : Counted Unit := ⟨(), n⟩

/-- One real addition. -/
def add (x y : ℝ) : Counted ℝ := ⟨x + y, 1⟩
/-- One real subtraction. -/
def sub (x y : ℝ) : Counted ℝ := ⟨x - y, 1⟩
/-- One real multiplication. -/
def mul (x y : ℝ) : Counted ℝ := ⟨x * y, 1⟩
/-- One real division. -/
def div (x y : ℝ) : Counted ℝ := ⟨x / y, 1⟩
/-- One comparison `x ≤ y`. -/
def le (x y : ℝ) : Counted Bool := ⟨decide (x ≤ y), 1⟩
/-- One comparison `x < y`. -/
def lt (x y : ℝ) : Counted Bool := ⟨decide (x < y), 1⟩
/-- One equality test `x = y`. -/
def eq (x y : ℝ) : Counted Bool := ⟨decide (x = y), 1⟩
/-- One comparison with a possibly-dummy left point: `p < z` (`−∞ < z` always). -/
def ltBot (p : WithBot ℝ) (z : ℝ) : Counted Bool := ⟨decide (p < (z : WithBot ℝ)), 1⟩
/-- One comparison with a possibly-dummy right point: `z < q` (`z < +∞` always). -/
def ltTop (z : ℝ) (q : WithTop ℝ) : Counted Bool := ⟨decide ((z : WithTop ℝ) < q), 1⟩
/-- One query to an oracle `O` (cost `1`). -/
def query {α β : Type} (O : α → β) (a : α) : Counted β := ⟨O a, 1⟩
/-- One read of a stored table entry. -/
def lookup {α β : Type} (T : α → β) (a : α) : Counted β := ⟨T a, 1⟩

/-- Fill a table over the index list `dom`: every cell is computed once and paid for; the
stored table is the map `i ↦ (f i).val`. -/
def tabulate {ι β : Type} (dom : List ι) (f : ι → Counted β) : Counted (ι → β) :=
  ⟨fun i => (f i).val, (dom.map fun i => (f i).cost).sum⟩

/-- Run `f` on every element of a list, collecting the results. -/
def mapL {α β : Type} : List α → (α → Counted β) → Counted (List β)
  | [], _ => pure []
  | a :: l, f => do
      let b ← f a
      let r ← mapL l f
      pure (b :: r)

/-- `∃ a ∈ l, p a` by a full loop over `l` (every test is paid for). -/
def existsL {α : Type} : List α → (α → Counted Bool) → Counted Bool
  | [], _ => pure false
  | a :: l, p => do
      let b ← p a
      let c ← existsL l p
      pure (b || c)

/-- The first element of `l` passing the test (a full loop; every test is paid for). -/
def findL {α : Type} : List α → (α → Counted Bool) → Counted (Option α)
  | [], _ => pure none
  | a :: l, p => do
      let b ← p a
      let r ← findL l p
      pure (if b then some a else r)

/-- The maximum of `init` and the values `f a`, `a ∈ l` (one comparison per element). -/
def maxL {α : Type} (init : ℝ) : List α → (α → Counted ℝ) → Counted ℝ
  | [], _ => pure init
  | a :: l, f => do
      let v ← f a
      let w ← maxL init l f
      let b ← le v w
      pure (if b then w else v)

/-- Insertion of `x` into a sorted list (one comparison per visited element). -/
def insertC (x : ℝ) : List ℝ → Counted (List ℝ)
  | [] => pure [x]
  | y :: ys => do
      let b ← le x y
      if b then pure (x :: y :: ys) else do
        let r ← insertC x ys
        pure (y :: r)

/-- Insertion sort with every comparison paid for. -/
def sortC : List ℝ → Counted (List ℝ)
  | [] => pure []
  | x :: xs => do
      let s ← sortC xs
      insertC x s

/-- The sum of the values `f a`, `a ∈ l` (one addition per element). -/
def sumL {α : Type} (l : List α) (f : α → Counted ℝ) : Counted ℝ := do
  let xs ← mapL l f
  ⟨xs.sum, xs.length⟩

/-- `2^n` by `n` multiplications. -/
def powTwo : ℕ → Counted ℝ
  | 0 => pure 1
  | n + 1 => do
      let p ← powTwo n
      mul p 2

/-- Keep the elements passing a paid test. -/
def filterL {α : Type} : List α → (α → Counted Bool) → Counted (List α)
  | [], _ => pure []
  | a :: l, p => do
      let b ← p a
      let r ← filterL l p
      pure (if b then a :: r else r)

end Counted

end HotellingEq


