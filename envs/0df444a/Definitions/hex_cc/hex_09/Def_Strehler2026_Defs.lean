-- Prove2me | Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
-- name    : Strehler2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:38:40.640428+00:00
-- url     : https://prove2.me/theorems/cc098318-f6d5-5bf8-b4f1-25801fff2505
-- title:
--   Definitions: piles of two cards, moves, a(n), the potential Psi, events, sigma and standard moves
-- statement:
--   Positions are lists of piles (multisets of card labels); start [n,n],...,[1,1] and goal [1,1],...,[n,n]; a move swaps a card x of pile i with a card y != x of pile i+1; ReachIn k p q means q is reached from p in exactly k moves; a(n) is the least such k from start to goal (OEIS A013927); Psi = (1/2) sum over piles i<j and cards u in pile i, v in pile j of sgn(u - v); lambda(o) = 0, 1/2 or 1; a pile is homogeneous if its two cards are equal, and a move opens (closes) a pile that is homogeneous before (after) it; sigma renames v to n+1-v; a standard move maps ([l,h],[l',h']) to ([l',l],[h',h]) with h > l'.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Section 2, Definition 1, Section 3

import Mathlib

/-!
# Strehler (2026): reversing piles of two cards by adjacent transpositions

Definitions for M. Strehler, *Reversing piles of two cards by adjacent transpositions:
values of OEIS A013927 up to n = 27*, arXiv:2612.11309v1 (2026).

There are `n` piles in a row, each holding two cards. Cards are named by their destination
pile (labels `1, …, n`): the start position is `[n,n], [n-1,n-1], …, [1,1]` and the goal is
`[1,1], [2,2], …, [n,n]`. A move at the boundary `i | i+1` takes a card `x` from pile `i` and
a card `y ≠ x` from pile `i+1` and exchanges them. `a n` is the least number of moves that
turns the start into the goal (OEIS A013927).

A position is a list of piles, left to right; a pile is a multiset of card labels.
-/

namespace Strehler2026

/-- A position: the piles from left to right, each a multiset of card labels. -/
abbrev Position := List (Multiset ℕ)

/-- Start position: pile `i` (0-based, `i < n`) holds two cards `n - i`. -/
def start (n : ℕ) : Position := (List.range n).map fun i => {n - i, n - i}

/-- Goal position: pile `i` (0-based, `i < n`) holds two cards `i + 1`. -/
def goal (n : ℕ) : Position := (List.range n).map fun i => {i + 1, i + 1}

/-- One move: at some boundary, a card `x` of the left pile (other card `z`) and a card
`y ≠ x` of the right pile (other card `w`) are exchanged; all other piles stay. -/
def IsMove (p q : Position) : Prop :=
  ∃ (pre post : Position) (x y z w : ℕ), x ≠ y ∧
    p = pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post ∧
    q = pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post

/-- `ReachIn k p q`: `q` is obtained from `p` by exactly `k` moves. -/
inductive ReachIn : ℕ → Position → Position → Prop
  | refl (p : Position) : ReachIn 0 p p
  | step {k : ℕ} {p q r : Position} : IsMove p q → ReachIn k q r → ReachIn (k + 1) p r

/-- `a n` (OEIS A013927): the least number of moves from `start n` to `goal n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | ReachIn k (start n) (goal n)}

/-- `∑_{u ∈ A, v ∈ B} sgn(u - v)` for two piles (or blocks) `A`, `B`. -/
def cross (A B : Multiset ℕ) : ℤ :=
  (A.map fun u => (B.map fun v => Int.sign ((u : ℤ) - (v : ℤ))).sum).sum

/-- `∑ sgn(u - v)` over all pairs of cards `u` in pile `i`, `v` in pile `j`, `i < j`:
each pile is paired with all piles to its right. -/
def sumSgn : Position → ℤ
  | [] => 0
  | A :: rest => cross A rest.sum + sumSgn rest

/-- The potential of Definition 1: `Ψ = ½ ∑_{i<j} ∑_{u ∈ pile i, v ∈ pile j} sgn(u - v)`. -/
def Psi (p : Position) : ℚ := (sumSgn p : ℚ) / 2

/-- The weight `λ(o)` of Lemma 2 for a forward move exchanging `x > y`:
`0` if `y < o < x`, `1/2` if `o = x` or `o = y`, and `1` otherwise. -/
def lam (x y o : ℕ) : ℚ :=
  if y < o ∧ o < x then 0 else if o = x ∨ o = y then 1 / 2 else 1

/-- A pile is homogeneous if its two cards are equal. -/
def IsHom (A : Multiset ℕ) : Prop := ∃ c, A = {c, c}

open Classical in
/-- Number of events of a move that changes the piles `P₁, P₂` into `Q₁, Q₂`: a pile is
opened if it is homogeneous before the move, and closed if it is homogeneous after it. -/
noncomputable def events (P₁ P₂ Q₁ Q₂ : Multiset ℕ) : ℕ :=
  (if IsHom P₁ then 1 else 0) + (if IsHom Q₁ then 1 else 0) +
    (if IsHom P₂ then 1 else 0) + (if IsHom Q₂ then 1 else 0)

/-- The renaming `σ : v ↦ n + 1 - v` applied to all cards. -/
def sigma (n : ℕ) (p : Position) : Position := p.map (Multiset.map fun v => n + 1 - v)

/-- A standard move at the boundary `j | j+1` (0-based `j`):
`([ℓ, h], [ℓ', h']) ↦ ([ℓ', ℓ], [h', h])` with `ℓ ≤ h`, `ℓ' ≤ h'` and `h > ℓ'`. -/
def IsStdMoveAt (j : ℕ) (p q : Position) : Prop :=
  ∃ (pre post : Position) (l h l' h' : ℕ), pre.length = j ∧ l ≤ h ∧ l' ≤ h' ∧ l' < h ∧
    p = pre ++ ({l, h} : Multiset ℕ) :: ({l', h'} : Multiset ℕ) :: post ∧
    q = pre ++ ({l', l} : Multiset ℕ) :: ({h', h} : Multiset ℕ) :: post

/-- `StdRun js p q`: standard moves at the boundaries `js` (in order) lead from `p` to `q`. -/
inductive StdRun : List ℕ → Position → Position → Prop
  | nil (p : Position) : StdRun [] p p
  | cons {j : ℕ} {js : List ℕ} {p q r : Position} :
      IsStdMoveAt j p q → StdRun js q r → StdRun (j :: js) p r

/-- A standard move as in the proof of Lemma 9, where in addition `ℓ' ≤ ℓ` and `h' ≤ h`
(so that `[ℓ', ℓ]` and `[h', h]` are written as sorted pairs). -/
def IsMonoStdMoveAt (j : ℕ) (p q : Position) : Prop :=
  ∃ (pre post : Position) (l h l' h' : ℕ), pre.length = j ∧ l ≤ h ∧ l' ≤ h' ∧ l' < h ∧
    l' ≤ l ∧ h' ≤ h ∧
    p = pre ++ ({l, h} : Multiset ℕ) :: ({l', h'} : Multiset ℕ) :: post ∧
    q = pre ++ ({l', l} : Multiset ℕ) :: ({h', h} : Multiset ℕ) :: post

/-- `MonoStdRun js p q`: as `StdRun`, with every move as in `IsMonoStdMoveAt`. -/
inductive MonoStdRun : List ℕ → Position → Position → Prop
  | nil (p : Position) : MonoStdRun [] p p
  | cons {j : ℕ} {js : List ℕ} {p q r : Position} :
      IsMonoStdMoveAt j p q → MonoStdRun js q r → MonoStdRun (j :: js) p r

end Strehler2026


