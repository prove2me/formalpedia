-- Prove2me | Definitions.hex_bd.hex_d8.Def_Sublemma_Defs_oeis_a286430
-- name    : Sublemma_Defs_oeis_a286430
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:25.922759+00:00
-- url     : https://prove2.me/theorems/bdd8c408-9d34-5878-b396-b818809c05cc
-- title:
--   Definitions for A286430 and the initial values of the island water sequence
-- statement:
--   Supporting definitions for A286430 and the initial values of the island water sequence.
-- source:
--   https://oeis.org/A286430

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a286430
open Finset
open scoped Pointwise
open PowerSeries

namespace Problem

abbrev Cell := ℤ × ℤ

noncomputable def square (a b : ℤ) : Finset Cell := Icc a b ×ˢ Icc a b

noncomputable abbrev board (n : ℕ) := square 0 n

noncomputable abbrev inside (n : ℕ) := square 1 ((n:ℤ)-1)

def Near (p q : Cell) : Prop :=
  q.1-1 ≤ p.1 ∧ p.1 ≤ q.1+1 ∧ q.2-1 ≤ p.2 ∧ p.2 ≤ q.2+1

def Rook (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))

def Linked (R : Cell → Cell → Prop) (S : Finset Cell) : Prop :=
  ∀ f : Cell → Bool, (∀ p ∈ S, ∀ q ∈ S, R p q → f p = f q) →
    ∀ p ∈ S, ∀ q ∈ S, f p = f q

noncomputable def halo (S : Finset Cell) := S + square (-1) 1

structure Terrain (n : ℕ) (h : Cell → ℕ) : Prop where
  range : ∀ p ∈ board n, 1 ≤ h p ∧ h p ≤ (n+1)^2
  inj : Set.InjOn h (board n : Set Cell)

structure Island (n H : ℕ) (h : Cell → ℕ) (I W : Finset Cell) : Prop where
  land : I.Nonempty
  landInterior : I ⊆ inside n
  waterInterior : W ⊆ inside n
  landConnected : Linked Near I
  waterConnected : Linked Rook W
  dry : ∀ p ∈ I, H < h p
  wet : ∀ p ∈ W, h p < H
  surround : halo I \ I ⊆ W
  bank : ∀ p ∈ W, ∀ q ∈ board n, Rook p q → q ∉ W → H ≤ h q
  spill : ∃ w ∈ W, ∃ s ∈ board n, Rook w s ∧ h s = H ∧
    ∃ q ∈ board n \ inside n, Relation.ReflTransGen
      (fun a b => Rook a b ∧ b ∈ board n ∧ h b ≤ H) s q

def volume (h : Cell → ℕ) (H : ℕ) (W : Finset Cell) := ∑ p ∈ W, (H-h p)

def areas (n : ℕ) : Set ℕ := {v | v = 0 ∨
  ∃ h H I W, Terrain n h ∧ Island n H h I W ∧ v = I.card}

noncomputable def largest (n : ℕ) := sSup (areas n)

def volumes (n : ℕ) : Set ℕ := {v | ∃ h H I W,
  Terrain n h ∧ Island n H h I W ∧ I.card = largest n ∧ v = volume h H W}

noncomputable def leastWater (n : ℕ) := sInf (volumes n)

abbrev Series := PowerSeries ℤ

noncomputable def series (a : ℕ → ℕ) : Series := PowerSeries.mk fun n => (a n:ℤ)

end Problem

open Problem
end Sublemma.Defs.oeis_a286430


