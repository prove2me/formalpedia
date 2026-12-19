-- Prove2me | Definitions.hex_7e.hex_e0.Def_P06_LocalChainRankBarrierModel
-- name    : P06_LocalChainRankBarrierModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T23:04:15.338032+00:00
-- url     : https://prove2.me/theorems/7ee014d7-2369-589a-ae04-4833fc66bc52
-- title:
--   Window-local coefficients and implication-chain separators
-- statement:
--   For an m-edge directed implication chain, assignments are Boolean values on its m+1 vertices, and edge i is violated exactly by the pattern 1→0. A coefficient map is local at radius t when its value depends only on the clipped vertex window [i−t,i+1+t]. The model defines the weighted sum of native edge violations and the count of disjoint full windows, equal to the ceiling of max(0,m−2t)/(2t+2).
-- source:
--   Formalization of research candidate 6db2c1c3 (2026-12-18), source record research-archive/math-seats/live/2026-12-18/P06-20261218T042545Z.jsonl; local-window separator obstruction only.

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace LocalChainRankBarrier

/-- The coefficient field for chain violations. -/
abbrev F2 := ZMod 2

instance f2Prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Boolean values on the `m+1` vertices of an `m`-edge chain. -/
abbrev Assignment (m : ℕ) := Fin (m + 1) → Bool

/-- The native falsity indicator for the directed implication edge `i → i+1`. -/
def edgeViolation {m : ℕ} (x : Assignment m) (i : Fin m) : Prop :=
  x i.castSucc = true ∧ x i.succ = false

/-- Membership in the clipped radius-`t` vertex window of edge `i`. -/
def inRadiusWindow {m : ℕ} (t : ℕ) (i : Fin m) (k : Fin (m + 1)) : Prop :=
  i.val ≤ k.val + t ∧ k.val ≤ i.val + t + 1

/-- Locality means arbitrary Boolean functions of this window; no polynomial
or circuit representation of the coefficient is assumed. -/
def LocalOnWindow {V : Type*} {m : ℕ} (t : ℕ)
    (a : Fin m → Assignment m → V) : Prop :=
  ∀ i x y, (∀ k : Fin (m + 1), inRadiusWindow t i k → x k = y k) → a i x = a i y

/-- A canonical witness assignment: an initial prefix through the first
selected descent, followed by a local run of ones before every selected edge. -/
def activeAt {m : ℕ} (t : ℕ) (S : Finset (Fin m)) (k : Fin (m + 1)) : Prop :=
  (∀ j ∈ S, k.val ≤ j.val) ∨
    ∃ j ∈ S, j.val ≤ k.val + t ∧ k.val ≤ j.val

noncomputable def descendingAssignment {m : ℕ} (t : ℕ)
    (S : Finset (Fin m)) : Assignment m := by
  classical
  exact fun k => decide (activeAt t S k)

/-- Selected edges have a full, untruncated local window. -/
def WindowMargins {m : ℕ} (t : ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, t ≤ i.val ∧ i.val + t + 1 ≤ m

/-- Selected edge windows have disjoint supports when their centers are ordered. -/
def WindowSeparated {m : ℕ} (t : ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → i.val + (2 * t + 2) ≤ j.val

/-- Evaluate the coefficient-weighted sum of native edge violations. The
conditional is multiplication by the Boolean value `F_i(x)∈F₂`. -/
noncomputable def weightedViolationSum {V : Type*} [AddCommGroup V] {m : ℕ}
    (a : Fin m → Assignment m → V) (x : Assignment m) : V := by
  classical
  exact ∑ i : Fin m, if edgeViolation x i then a i x else 0

/-- Number of full, pairwise disjoint radius-`t` edge windows available in a
chain of length `m`; natural subtraction saturates the expression at zero. -/
def windowCount (m t : ℕ) : ℕ :=
  (m - 2 * t + (2 * t + 2) - 1) / (2 * t + 2)
/-- The regularly spaced, first-in-window edge indices used to realize
`windowCount` disjoint full windows. -/
def edgeIndex (t k : ℕ) : ℕ := t + (2 * t + 2) * k

/-- The local separator rank obstruction, stated for an arbitrary finite-
dimensional `F₂` vector space (hence in particular for any finite field
extension of `F₂`). -/
def Statement : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {m t : ℕ} (a : Fin m → Assignment m → V),
    LocalOnWindow t a →
    (∀ x : Assignment m,
      x ⟨0, Nat.zero_lt_succ m⟩ = true →
      x ⟨m, Nat.lt_succ_self m⟩ = false →
      weightedViolationSum a x ≠ 0) →
    windowCount m t ≤ Module.finrank F2 V

end LocalChainRankBarrier


