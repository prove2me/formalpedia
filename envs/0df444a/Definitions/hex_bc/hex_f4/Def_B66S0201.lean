-- Prove2me | Definitions.hex_bc.hex_f4.Def_B66S0201
-- name    : B66S0201
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:35:32.691691+00:00
-- url     : https://prove2.me/theorems/bcf4b0f5-ca62-5ca7-8cef-9f853119287c
-- title:
--   Normalized query order vectors and canonical block positions
-- statement:
--   The ordinary input class is uniform over relabelings. Each special class retains its own coordinate. In the special-last case the final special test is skipped; in the ordinary-last case one ordinary query is skipped when that item is the mark.
-- source:
--   Formalized research result, inventory entry S02-01.

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

noncomputable section
namespace SingleMark

structure Gaps (h m : ℕ) where
  before : Fin h → Fin (m+1)
  ordered : Monotone before

def cut (h m : ℕ) (j : Fin (h+1)) : Gaps h m where
  before i := if i.val<j.val then 0 else ⟨m,Nat.lt_succ_self _⟩
  ordered := by
    intro i k hik
    by_cases hk : k.val<j.val
    · simp [hk,show i.val<j.val from Nat.lt_of_le_of_lt hik hk]
    · simp [hk]; split <;> simp

inductive Order (h m : ℕ)
  | ordinaryLast (σ : Equiv.Perm (Fin h)) (a : Gaps h (m-1))
  | specialLast (σ : Equiv.Perm (Fin h)) (a : Gaps (h-1) m)

/-- Rank-ordered costs of special queries; assignment to a named coordinate
is by inverse permutation. Coordinate `none` is the uniformly relabeled
ordinary mark. On a zero-error path, the very last coordinate is inferred
without paying its query cost. -/
def vector {h m : ℕ} (a : ℝ) (c : Fin h → ℝ) : Order h m → Option (Fin h) → ℝ
  | .ordinaryLast σ g, none =>
      a * ((m:ℝ)+1)/2 - a/(m:ℝ) + (∑ i, c (σ i)*((m:ℝ)-(g.before i).val))/(m:ℝ)
  | .ordinaryLast σ g, some j =>
      let i := σ.symm j
      a * (g.before i).val + ∑ k ∈ Finset.univ.filter (fun k => k≤i), c (σ k)
  | .specialLast σ g, none =>
      a * ((m:ℝ)+1)/2 + (∑ i : Fin (h-1),
        c (σ (Fin.castLE (Nat.sub_le h 1) i))*((m:ℝ)-(g.before i).val))/(m:ℝ)
  | .specialLast σ g, some j =>
      let i := σ.symm j
      if hi : i.val<h-1 then
        a * (g.before ⟨i.val,hi⟩).val + ∑ k ∈ Finset.univ.filter (fun k => k≤i), c (σ k)
      else a*m + ∑ k ∈ Finset.univ.filter (fun k => k.val<h-1), c (σ k)

/-- A canonical order has all ordinary queries in a single intervening gap,
with the special order and the identity of the final class unchanged. -/
abbrev Representative (h : ℕ) := Equiv.Perm (Fin h) × (Fin (h+1) ⊕ Fin ((h-1)+1))

def representative {h : ℕ} (m : ℕ) : Representative h → Order h m
  | (σ,.inl j) => .ordinaryLast σ (cut h (m-1) j)
  | (σ,.inr j) => .specialLast σ (cut (h-1) m j)

end SingleMark


