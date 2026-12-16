-- Prove2me | Definitions.hex_af.hex_36.Def_P04AResult
-- name    : P04AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:00:42.758618+00:00
-- url     : https://prove2.me/theorems/af362df7-afaf-5c9e-8bb6-ac647cdb770a
-- title:
--   Point-indexed dictionaries with bounded interval load
-- statement:
--   Points are zero based and subintervals are half open. A usable interval key must be listed at every point it contains. This represents a fixed dictionary, not a query-dependent choice of keys.
-- source:
--   P04, 6 December 2026, interval keys, 04:18 and 04:28 UTC.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Prod
namespace IntervalKeys
open Finset
abbrev Key := ℕ × ℕ
/-- The fixed dictionary is indexed by point. A key is usable only if it
is listed at every point it contains; unused entries need not be present. -/
abbrev Bank := ℕ → Finset Key
def Load (B : Bank) (D : ℕ) := ∀ x, (B x).card ≤ D
def Present (B : Bank) (l r : ℕ) := ∀ x, l ≤ x → x < r → (l,r) ∈ B x
/-- Half-open intervals allow empty end pieces. No disjointness is imposed. -/
def Uses (B : Bank) (k l r : ℕ) := ∃ A : Finset Key, A.card ≤ k ∧
  (∀ p ∈ A, l ≤ p.1 ∧ p.2 ≤ r ∧ Present B p.1 p.2) ∧
  ∀ x, l ≤ x → x < r → ∃ p ∈ A, p.1 ≤ x ∧ x < p.2

def Covers (B : Bank) (k n : ℕ) := ∀ l r, l ≤ r → r ≤ n → Uses B k l r

/-- The lower estimate applies to arbitrary overlapping representations.
The construction works up to m^k points, so one can choose the least such m. -/
def Bounds :=
  (∀ (B : Bank) k n D, 0<n → Load B D → Covers B k n → n^2 ≤ 4*(3*D)^k) ∧
  (∀ k m : ℕ, 1≤k → 1≤m → ∃ B, Load B (16*k*m^2) ∧ Covers B k (m^k))
end IntervalKeys


