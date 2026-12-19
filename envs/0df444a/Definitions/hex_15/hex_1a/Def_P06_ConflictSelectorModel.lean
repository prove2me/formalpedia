-- Prove2me | Definitions.hex_15.hex_1a.Def_P06_ConflictSelectorModel
-- name    : P06_ConflictSelectorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:55:51.111134+00:00
-- url     : https://prove2.me/theorems/151aca78-a8b8-5438-b635-e697213e3755
-- title:
--   Conflict selectors and Boolean support coefficients over F₂
-- statement:
--   For a finite coordinate type I, selector I d is the ordinary multivariate polynomial over ZMod 2 obtained by summing the products of distinct variables indexed by all nonempty subsets of size at most d. The active set of a vector consists of its nonzero coordinates. The point of S is its indicator vector, and bit S is zero for the empty set and one otherwise. OnCube p U tests p on every such point for S contained in U, with all other coordinates fixed to zero. Multilinearity means individual degree at most one. The reduced coefficient for T sums coefficients of all monomials whose positive-exponent coordinates are exactly T, whereas square T is the exponent vector with ones on T and zero elsewhere.
-- source:
--   New Lean proof of the selector construction and sharpness argument in P06:v3:20261218T114545Z:01, proof paragraphs 2 and 3 (parent 43b127d0c7003ab0db806c375bc1201f4898c549; a5d37335.json SHA-256 2fc3b41c0c5a76c930c280dc7ea23c3e2718e53b94a677a78e08318a0b6d9a5f). The support reduction for arbitrary polynomials and the exact degree min(d,n) are proved here. No graph, proof-system or complexity claim is included.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finset.Powerset

namespace ConflictSelector
open MvPolynomial

abbrev B := ZMod 2
abbrev Poly (ι : Type) := MvPolynomial ι B

variable {ι : Type} [DecidableEq ι]

def point (S : Finset ι) (i : ι) : B := if i ∈ S then 1 else 0

def bit (T : Finset ι) : B := if T = ∅ then 0 else 1

noncomputable def square (T : Finset ι) : ι →₀ ℕ := Finsupp.indicator T (fun _ _ => 1)

noncomputable def reduced (p : Poly ι) (T : Finset ι) : B :=
  ∑ m ∈ p.support, if m.support = T then coeff m p else 0

def Multilinear (p : Poly ι) : Prop := ∀ i, degreeOf i p ≤ 1

def OnCube (p : Poly ι) (U : Finset ι) : Prop :=
  ∀ S ⊆ U, eval (point S) p = bit S

variable [Fintype ι]

def active (c : ι → B) : Finset ι := Finset.univ.filter fun i => c i ≠ 0

noncomputable def selector (ι : Type) [Fintype ι] (d : ℕ) : Poly ι :=
  ∑ T ∈ (Finset.univ : Finset ι).powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ d),
    ∏ i ∈ T, X i

def Statement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ),
    (Multilinear (selector ι d) ∧ (selector ι d).totalDegree = min d (Fintype.card ι) ∧
      constantCoeff (selector ι d) = 0 ∧
      ∀ c : ι → B, (active c).card ≤ d → eval c (selector ι d) = bit (active c)) ∧
    (∀ (p : Poly ι) (S : Finset ι), eval (point S) p = ∑ T ∈ S.powerset, reduced p T) ∧
    (∀ (p : Poly ι) (U : Finset ι), OnCube p U →
      (∀ T ⊆ U, reduced p T = bit T) ∧
      (Multilinear p → ∀ T ⊆ U, coeff (square T) p = bit T) ∧
      U.card ≤ p.totalDegree ∧ (U.card = d + 1 → ¬ p.totalDegree ≤ d))

end ConflictSelector


