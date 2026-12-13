-- Prove2me | Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
-- name    : Davidiuk2026Chores_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:59:33.58137+00:00
-- url     : https://prove2.me/theorems/eb91b766-a0dd-5e16-a8f0-af339063d067
-- title:
--   Two-type chore allocations: completeness, additive costs, EFX, Pareto optimality, threshold-properness, water filling, the allocations W(t, k), mixed EFX and PO
-- statement:
--   Agents Fin n; agent i receives a i chores of type A and b i of type B. IsCompleteAlloc: the counts sum to mA and mB. cost α β i x y = α i x + β i y. IsEFX (Def. 2.1): for all i, j, if a i ≥ 1 then cost_i(X_i) - α i ≤ cost_i(X_j), and if b i ≥ 1 then cost_i(X_i) - β i ≤ cost_i(X_j). ParetoDominates / IsPO (Def. 2.2): no complete allocation lowers some cost and raises none. IsThresholdProper r a b t (Def. 2.3, normalized costs 1 and r i): a i < r i for i < t and r j b j < 1 for j > t. wfStep / wf: water filling (Section 4.1), one A chore at a time to an agent of minimum load a i + ρ b i, ties to the larger index. bvec mB t k: the B counts of W(t, k) in eq. (4) with 0-based pivot t; avec: A counts by water filling at ratio r t; WProper: a i < r i before the pivot. IsEFXMixed / IsPOMixed (Def. 2.4, Section 7): one good type A and one chore type B with utilities α i x - β i y.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Sections 2, 4.1, 4.2 and 7

import Mathlib

/-!
# Definitions for Davidiuk, Dementiev and Ignatiev (2026), EFX and PO for two types of chores

Source: V. Davidiuk, Y. Dementiev, A. Ignatiev, "EFX and PO Allocation Exists for Two Types of
Chores", arXiv:2612.15762 (2026).

Conventions. There are `n` agents `Fin n` and two chore types `A` and `B`, with `mA` and `mB`
chores. Chores of one type are identical, so an allocation is recorded by two count vectors:
agent `i` receives `a i` chores of type `A` and `b i` chores of type `B`. Agent `i` has
per-chore costs `α i` (type `A`) and `β i` (type `B`), and its cost for a bundle `(x, y)` is
`α i * x + β i * y` (additive costs).
-/

namespace Davidiuk2026Chores

open Finset

variable {n : ℕ}

/-- A complete allocation: every chore of each type is assigned to exactly one agent. -/
def IsCompleteAlloc (mA mB : ℕ) (a b : Fin n → ℕ) : Prop :=
  ∑ i, a i = mA ∧ ∑ i, b i = mB

/-- Agent `i`'s additive cost for a bundle with `x` chores of type `A` and `y` of type `B`. -/
def cost (α β : Fin n → ℝ) (i : Fin n) (x y : ℕ) : ℝ :=
  α i * x + β i * y

/-- Definition 2.1 (EFX for chores): for all agents `i, j` and every chore `e` in `i`'s bundle,
the cost to `i` of its bundle without `e` is at most its cost for `j`'s bundle. Removing a type
`A` chore is possible when `a i ≥ 1` and lowers the cost by `α i`; removing a type `B` chore is
possible when `b i ≥ 1` and lowers it by `β i`. -/
def IsEFX (α β : Fin n → ℝ) (a b : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n,
    (1 ≤ a i → cost α β i (a i) (b i) - α i ≤ cost α β i (a j) (b j)) ∧
    (1 ≤ b i → cost α β i (a i) (b i) - β i ≤ cost α β i (a j) (b j))

/-- Definition 2.2: the allocation `(a', b')` Pareto-dominates `(a, b)` if it is complete, no
agent's cost increases, and some agent's cost strictly decreases. -/
def ParetoDominates (mA mB : ℕ) (α β : Fin n → ℝ) (a' b' a b : Fin n → ℕ) : Prop :=
  IsCompleteAlloc mA mB a' b' ∧ (∀ i, cost α β i (a' i) (b' i) ≤ cost α β i (a i) (b i)) ∧
    ∃ i, cost α β i (a' i) (b' i) < cost α β i (a i) (b i)

/-- Definition 2.2: Pareto optimality, no complete allocation Pareto-dominates `(a, b)`. -/
def IsPO (mA mB : ℕ) (α β : Fin n → ℝ) (a b : Fin n → ℕ) : Prop :=
  ¬ ∃ a' b' : Fin n → ℕ, ParetoDominates mA mB α β a' b' a b

/-- Definition 2.3 (threshold-proper with pivot `t`), for normalized costs `c_i(A) = 1`,
`c_i(B) = r i`: `a i < r i` for `i < t` and `r j * b j < 1` for `j > t`. -/
def IsThresholdProper (r : Fin n → ℝ) (a b : Fin n → ℕ) (t : Fin n) : Prop :=
  (∀ i, i < t → (a i : ℝ) < r i) ∧ (∀ j, t < j → r j * b j < 1)

/-- One step of water filling (Section 4.1) with coefficient `ρ` for type `B`: give one more
`A` chore to an agent of minimum load `a i + ρ * b i`, ties broken in favour of the larger
index. With no agents nothing changes. -/
noncomputable def wfStep (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ) : Fin n → ℕ :=
  if h : (univ : Finset (Fin n)).Nonempty then
    Function.update a
      ((univ.filter fun i => (a i : ℝ) + ρ * b i =
          univ.inf' h (fun j => (a j : ℝ) + ρ * b j)).max'
        (by
          obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
          exact ⟨i, by simp [hi]⟩))
      (a ((univ.filter fun i => (a i : ℝ) + ρ * b i =
          univ.inf' h (fun j => (a j : ℝ) + ρ * b j)).max'
        (by
          obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
          exact ⟨i, by simp [hi]⟩)) + 1)
  else a

/-- Water filling `WF_ρ(b)` after `s` assignments, starting from `a = 0`. -/
noncomputable def wf (ρ : ℝ) (b : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | s + 1 => wfStep ρ b (wf ρ b s)

/-- The `B` counts of `W(t, k)` (eq. (4)), with 0-based pivot `t`: the `t.val` agents before the
pivot share `mB - k` chores as evenly as possible, extra chores going to smaller indices; the
pivot gets `k`; agents after the pivot get none. With `t.val = 0` and `k = mB` this is the
allocation `W(1, mB)` that gives every `B` chore to the first agent. -/
def bvec (mB : ℕ) (t : Fin n) (k : ℕ) (i : Fin n) : ℕ :=
  if i < t then (mB - k) / t.val + (if i.val < (mB - k) % t.val then 1 else 0)
  else if i = t then k else 0

/-- The `A` counts of `W(t, k)`: water filling at the pivot's ratio `r t`. -/
noncomputable def avec (r : Fin n → ℝ) (mA mB : ℕ) (t : Fin n) (k : ℕ) : Fin n → ℕ :=
  wf (r t) (bvec mB t k) mA

/-- `W(t, k)` is proper (Section 4.2): `a i < r i` before the pivot. -/
def WProper (r : Fin n → ℝ) (mA mB : ℕ) (t : Fin n) (k : ℕ) : Prop :=
  ∀ i, i < t → (avec r mA mB t k i : ℝ) < r i

/-- Section 7, Definition 2.4 (EFX for one good type `A` and one chore type `B`): utilities
`v_i(x, y) = α i * x - β i * y`; for every pair `i ≠ j`, removing any good from `j`'s bundle or
any chore from `i`'s own bundle removes `i`'s envy. -/
def IsEFXMixed (α β : Fin n → ℝ) (a b : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (1 ≤ a j → α i * a j - β i * b j - α i ≤ α i * a i - β i * b i) ∧
    (1 ≤ b i → α i * a j - β i * b j ≤ α i * a i - β i * b i + β i)

/-- Section 7: Pareto optimality for utilities `α i * x - β i * y` (maximized): no complete
allocation weakly increases every agent's utility and strictly increases some agent's. -/
def IsPOMixed (mA mB : ℕ) (α β : Fin n → ℝ) (a b : Fin n → ℕ) : Prop :=
  ¬ ∃ a' b' : Fin n → ℕ, IsCompleteAlloc mA mB a' b' ∧
    (∀ i, α i * a i - β i * b i ≤ α i * a' i - β i * b' i) ∧
    ∃ i, α i * a i - β i * b i < α i * a' i - β i * b' i

end Davidiuk2026Chores


