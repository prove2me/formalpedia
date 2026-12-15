-- Prove2me | Definitions.hex_20.hex_9f.Def_XYMatching
-- name    : XYMatching
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:39:08.155976+00:00
-- url     : https://prove2.me/theorems/209f3691-d5f8-5960-aa5b-e3ad7c8b18a2
-- title:
--   Dyadic scales and lifted matchings
-- statement:
--   An involution encodes matched cells. Auxiliary definitions track rows and columns selected by tuples.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace XYSort
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Tup (n r : ℕ) := (Fin r → Fin n) × (Fin r → Fin n)
variable {n r : ℕ}
def val (A B : Fin n → ℤ) (e : Cell n) := A e.1 + B e.2
def color (A B : Fin n → ℤ) (f : Cell n → Cell n) (e : Cell n) :=
  Nat.log 2 (val A B e - val A B (f e)).natAbs
def active (f : Cell n → Cell n) :=
  Finset.univ.filter (fun e => f e ≠ e)
def sparse (f : Cell n → Cell n) (c : Cell n → ℕ) (r : ℕ) : Prop :=
  ∀ (i : Fin n) (s : ℕ),
    4 * r^2 * (Finset.univ.filter (fun j => (i,j) ∈ active f ∧ c (i,j) = s)).card ≤ n ∧
    4 * r^2 * (Finset.univ.filter (fun j => (j,i) ∈ active f ∧ c (j,i) = s)).card ≤ n
def entry (x : Tup n r) (p : Cell r) : Cell n := (x.1 p.1, x.2 p.2)
def flipAt (f : Cell n → Cell n) (x : Tup n r) (p : Cell r) : Tup n r :=
  (Function.update x.1 p.1 (f (entry x p)).1, Function.update x.2 p.2 (f (entry x p)).2)
def uniqueAt (f : Cell n → Cell n) (c : Cell n → ℕ) (x : Tup n r) (p : Cell r) : Prop :=
  ∀ q : Cell r, entry x q ∈ active f → c (entry x q) = c (entry x p) → q = p
noncomputable def good (f : Cell n → Cell n) (c : Cell n → ℕ) (r : ℕ) := by
  classical
  exact Finset.univ.filter (fun e : Tup n r × Cell r =>
    entry e.1 e.2 ∈ active f ∧ uniqueAt f c e.1 e.2 ∧ uniqueAt f c (flipAt f e.1 e.2) e.2)
end XYSort


