-- Prove2me | Definitions.hex_f6.hex_13.Def_P06OrderResult
-- name    : P06OrderResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:12:19.732776+00:00
-- url     : https://prove2.me/theorems/f613f82e-6fe0-5d56-9dd9-e5ff2ba07e7f
-- title:
--   Pure elimination by side-pair and long-clause splice steps
-- statement:
--   A state separates local signed clauses from long positive words. The two step rules are exact cases of resolution elimination: one opposing local pair with the pivot absent elsewhere, or all long clauses resolved against the listed negative-pivot side clauses. A sweep processes each index exactly once.
-- source:
--   P06, pure elimination order comparison, 12 December 2026, 18:19 UTC.

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ElimGadgets
open Finset
inductive V | x | a | b deriving DecidableEq
open V
abbrev Clause := Finset (V × Bool)
abbrev Side := Finset Clause
abbrev Word (n : ℕ) := Fin n → Option V
abbrev Pack (n : ℕ) := Finset (Word n)
structure State (n : ℕ) where
  sides : Fin n → Side
  words : Pack n
variable {n : ℕ}
/-- Side clauses have only variables at one index. Long clauses contain
at most one positive literal at each index. `none` is an omitted literal. -/
def raw : Side := {{(x,false),(a,true)},{(x,false),(b,true)},{(a,false),(b,false)}}
def ban : Side := {{(a,false),(b,false)}}
def mid : Side := {{(x,false),(b,true)},{(x,false),(b,false)}}
def unitX : Side := {{(x,false)}}
def start (n : ℕ) : State n := ⟨fun _ => raw, {fun _ => some x}⟩

def Satisfies (F : State n) (s : Fin n → V → Bool) :=
  (∀ i, ∀ c ∈ F.sides i, ∃ l ∈ c, s i l.1 = l.2) ∧
    ∀ w ∈ F.words, ∃ i v, w i = some v ∧ s i v = true

def absent (v : V) (C : Side) := ∀ c ∈ C, (v,true) ∉ c ∧ (v,false) ∉ c

def tailLit : Option V → Clause
  | none => ∅
  | some v => {(v,true)}

def replaceAt (i : Fin n) (P : Pack n) (U : Finset (Option V)) : Pack n :=
  (P ×ˢ U).image (fun z => Function.update z.1 i z.2)

/-- Two exact cases of pure Davis–Putnam elimination used in these traces.
In the first there is one pair and no long clause on the pivot; in the second
all long clauses meet the pivot, and only the listed side tails oppose it. -/
inductive Step (i : Fin n) : V → State n → State n → ℕ → Prop
  | pair {v : V} {L : Fin n → Side} {P : Pack n} (C : Side) (u d : Clause)
      (h : L i = insert (insert (v,true) u) (insert (insert (v,false) d) C))
      (a : absent v (insert u (insert d C))) (off : ∀ w ∈ P, w i ≠ some v) :
      Step i v ⟨L,P⟩ ⟨Function.update L i (insert (u ∪ d) C),P⟩ 1
  | splice {L : Fin n → Side} {P : Pack n} (C : Side) (U : Finset (Option V))
      (h : L i = C ∪ U.image (fun l => insert (x,false) (tailLit l)))
      (a : absent x C) (off : some x ∉ U) (on : ∀ w ∈ P, w i = some x) :
      Step i x ⟨L,P⟩ ⟨Function.update L i C,replaceAt i P U⟩ (P.card*U.card)

/-- Each index of the indicated finite set is eliminated once, on one fixed variable. -/
inductive Sweep (v : V) : Finset (Fin n) → State n → State n → ℕ → Prop
  | nil (F) : Sweep v ∅ F F 0
  | snoc {I : Finset (Fin n)} {i F G H m k} (h : i ∉ I) (pre : Sweep v I F G m)
      (s : Step i v G H k) : Sweep v (insert i I) F H (m+k)

def cost (F : State n) := F.words.card + ∑ i, (F.sides i).card

def Initial (n : ℕ) :=
  (¬∃ s, Satisfies (start n) s) ∧
  (∀ i, ∀ c ∈ (start n).sides i, c.card = 2) ∧
  (∀ w ∈ (start n).words, 2 ≤ (univ.filter (fun i => w i ≠ none)).card) ∧
  (∀ i v, (∃ c ∈ (start n).sides i, (v,false) ∈ c) ∧
      ((∃ c ∈ (start n).sides i, (v,true) ∈ c) ∨ ∃ w ∈ (start n).words, w i = some v))

def Good (n : ℕ) := ∃ F G H p q r, Sweep a univ (start n) F p ∧
  Sweep b univ F G q ∧ Sweep x univ G H r ∧ p+q+r = 3*n ∧ (fun _ => none) ∈ H.words

/-- All long clauses have full support and only the remaining binary bans are negative. -/
def Bad (n : ℕ) := ∃ H, Sweep x univ (start n) H (2^(n+1)-2) ∧
    H.words.card = 2^n ∧ cost H = 2^n+n ∧ (∀ i, H.sides i = ban) ∧
    (∀ w ∈ H.words, ∀ i, w i = some a ∨ w i = some b) ∧
    (∀ w ∈ H.words, ∀ z ∈ H.words, (∀ i v, w i = some v → z i = some v) → w=z)
end ElimGadgets


