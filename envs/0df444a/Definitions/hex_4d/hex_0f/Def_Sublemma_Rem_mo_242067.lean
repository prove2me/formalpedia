-- Prove2me | Definitions.hex_4d.hex_0f.Def_Sublemma_Rem_mo_242067
-- name    : Sublemma_Rem_mo_242067
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:55.528116+00:00
-- url     : https://prove2.me/theorems/4d0fe47a-c441-5ae3-b62c-eb34c647981a
-- title:
--   Helpers for mo:242067
-- statement:
--   Lean definitions for Characterizing the RSK correspondence.
--
--   Source: https://mathoverflow.net/questions/242067/characterizing-the-rsk-corespondance
-- source:
--   https://mathoverflow.net/questions/242067/characterizing-the-rsk-corespondance

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Tableau := List (List ℕ)
abbrev Correspondence := List ℕ → Tableau × Tableau

def words (n : ℕ) : Set (List ℕ) :=
  {w | ∀ x ∈ w, 1 ≤ x ∧ x ≤ n}

def semistandard (p : Tableau) : Prop :=
  (∀ row ∈ p, row ≠ [] ∧ row.Pairwise (· ≤ ·)) ∧
  (∀ (i : ℕ) (upper lower : List ℕ),
    p[i]? = some upper → p[i + 1]? = some lower →
      lower.length ≤ upper.length ∧
      ∀ (j a b : ℕ), upper[j]? = some a → lower[j]? = some b → a < b)

def tableauPairs (n : ℕ) : Set (Tableau × Tableau) :=
  {pq | semistandard pq.1 ∧ semistandard pq.2 ∧
    pq.1.map List.length = pq.2.map List.length ∧ pq.1.flatten ∈ words n ∧
    pq.2.flatten.Perm (List.range' 1 pq.2.flatten.length)}

def IsSubtableau (p q : Tableau) : Prop :=
  ∀ (i j x : ℕ), ((p[i]?).bind (fun row => row[j]?)) = some x →
    ((q[i]?).bind (fun row => row[j]?)) = some x

/-- Row insertion bumps the first entry strictly larger than the inserted letter. -/
def insertRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: rest =>
      if x < y then (x :: rest, some y)
      else
        let (row, bumped) := insertRow x rest
        (y :: row, bumped)

/-- Returns the new tableau and the row index of its new cell. -/
def insertLetter (x : ℕ) : Tableau → Tableau × ℕ
  | [] => ([[x]], 0)
  | row :: rest =>
      let (newRow, bumped) := insertRow x row
      match bumped with
      | none => (newRow :: rest, 0)
      | some y =>
          let (newRest, i) := insertLetter y rest
          (newRow :: newRest, i + 1)

def recordCell (label : ℕ) : ℕ → Tableau → Tableau
  | _, [] => [[label]]
  | 0, row :: rest => (row ++ [label]) :: rest
  | i + 1, row :: rest => row :: recordCell label i rest

def rsk (w : List ℕ) : Tableau × Tableau :=
  let (p, q, _) := w.foldl (fun (p, q, k) x =>
    let (p', row) := insertLetter x p
    (p', recordCell (k + 1) row q, k + 1)) (([], [], 0) : Tableau × Tableau × ℕ)
  (p, q)

def rightYamanouchi (w : List ℕ) : Prop :=
  ∀ initial suffix : List ℕ, w = initial ++ suffix →
    ∀ i : ℕ, 1 ≤ i → suffix.count (i + 1) ≤ suffix.count i

def leftYamanouchi (w : List ℕ) : Prop :=
  rightYamanouchi w.reverse

def SatisfiesConditions (n : ℕ) (yamanouchi : List ℕ → Prop) (f : Correspondence) : Prop :=
  Set.BijOn f (words n) (tableauPairs n) ∧
    (∀ w ∈ words n, (f w).1.flatten.Perm w) ∧
    (∀ w ∈ words n, ∀ i, 1 ≤ i → i ≤ n →
      IsSubtableau (f w).2 (f (w ++ [i])).2) ∧
    (∀ w ∈ words n, yamanouchi w → f w = rsk w)

end Problem


