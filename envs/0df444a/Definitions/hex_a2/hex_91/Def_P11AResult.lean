-- Prove2me | Definitions.hex_a2.hex_91.Def_P11AResult
-- name    : P11AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:15:30.1333+00:00
-- url     : https://prove2.me/theorems/a2916cb6-d7f3-5d69-a10e-d10b34428e5d
-- title:
--   Odd orders and simultaneous misses in a fixed residue table
-- statement:
--   Each entry is the pair (two-adic exponent, odd part). A miss means zero remainder for every binomial, expressed as divisibility. The threshold sums Euler weights times the maximum applicable multiplicity.
-- source:
--   P11, 6 December 2026, odd-order coverage, 10:32 UTC.

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace OddOrder
open Finset Polynomial
abbrev P := Polynomial (ZMod 2)
abbrev Entry := ℕ × ℕ
def exponent (e : Entry) := 2^e.1 * e.2
noncomputable def factor (e : Entry) : P := X^(exponent e) - 1
def weight (t : Finset Entry) : ℕ :=
  ∑ d ∈ t.biUnion (fun e => e.2.divisors),
    Nat.totient d * 2^((t.filter fun e => d ∣ e.2).sup Prod.fst)

def Miss (t : Finset Entry) (p : P) := ∀ e ∈ t, factor e ∣ p

def Threshold (t : Finset Entry) :=
  (∃ p : P, p ≠ 0 ∧ Miss t p ∧ p.natDegree = weight t) ∧
  ∀ p : P, p.natDegree < weight t → (Miss t p ↔ p = 0)
end OddOrder


