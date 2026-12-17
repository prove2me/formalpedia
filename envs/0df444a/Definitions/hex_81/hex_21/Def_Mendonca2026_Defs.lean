-- Prove2me | Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
-- name    : Mendonca2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:23:47.437493+00:00
-- url     : https://prove2.me/theorems/812131a1-f89b-57ac-b4d3-967bccf033b4
-- title:
--   Symmetry classes of complete q-ary min-plus trees, their values, the defect count A, and Euler zigzag numbers
-- statement:
--   Op has two colours, min and plus. Cls q n is the type of symmetry classes of complete q-ary trees of depth n whose internal nodes are coloured min or plus: depth 0 is a single leaf, and a class of depth n + 1 is a root colour together with an unordered q-element multiset of classes of depth n. This is the paper's recursive description of an orbit under permutation of children. val q n c evaluates a class with every leaf equal to 1: plus adds the children's values and min takes the least one. A q N j counts classes of depth N whose value is q^N - (q - 1) j, so j is the defect measured in steps of q - 1. zigzag n counts permutations of {0,...,n-1} that alternate up, down, up, ..., which are the Euler zigzag numbers E_n (1, 1, 1, 2, 5, 16, 61, ...).
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Section 2 (model, evaluation, defect normalization) and Section 3 (Euler numbers)

import Mathlib

/-!
# Symmetry-reduced min-plus evaluation trees (Mendonça 2026, arXiv:2612.25142)

Definitions for the mission formalizing J. R. G. Mendonça, *Euler zigzag numbers in
symmetry-reduced min-plus evaluation trees* (2026).

A coloring of the complete rooted `q`-ary tree of depth `N` assigns `min` or `+` to every internal
vertex; leaves have value `1` and values are evaluated towards the root. Two colorings are
equivalent when they differ by permutations of sibling subtrees (the action of the automorphism
group of the unordered tree). As the paper notes, a class is determined recursively by its root
color and the unordered multiset of its `q` child classes. `Cls q N` is that recursive set of
classes: `Cls q 0` is the single leaf, and `Cls q (N+1) = Op × Sym (Cls q N) q`.
-/

namespace Mendonca2026

/-- The two internal operations. -/
inductive Op
  | min
  | plus
  deriving DecidableEq, Repr

instance : Fintype Op := ⟨{Op.min, Op.plus}, by intro x; cases x <;> simp⟩

/-- Classes of colorings of the complete `q`-ary tree of depth `N` up to child permutations:
a root color together with an unordered multiset of `q` child classes. -/
def Cls (q : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Op × Sym (Cls q n) q

instance instDecEqCls (q : ℕ) : (n : ℕ) → DecidableEq (Cls q n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    letI := instDecEqCls q n
    inferInstanceAs (DecidableEq (Op × Sym (Cls q n) q))

instance instFintypeCls (q : ℕ) : (n : ℕ) → Fintype (Cls q n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := instFintypeCls q n
    letI := instDecEqCls q n
    inferInstanceAs (Fintype (Op × Sym (Cls q n) q))

/-- The evaluated root value: leaves are `1`, a `plus` vertex sums its children, a `min`
vertex takes their minimum (computed in `WithTop ℕ`; the multiset is nonempty when `q ≥ 1`). -/
def val (q : ℕ) : (n : ℕ) → Cls q n → ℕ
  | 0, _ => 1
  | n + 1, (Op.plus, s) => (s.1.map (val q n)).sum
  | n + 1, (Op.min, s) => ((s.1.map (fun c => ((val q n c : ℕ) : WithTop ℕ))).inf).untopD 0

/-- `A q N j`: the number of classes of depth `N` whose root value is `q ^ N - (q - 1) * j`
(normalized defect `j`), written without subtraction. -/
def A (q N j : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Cls q N => val q N c + (q - 1) * j = q ^ N)).card

/-- Alternating (up-down) permutations of `Fin n`: `σ 0 < σ 1 > σ 2 < σ 3 > ...`. -/
def IsAlternating {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (h : i.val + 1 < n) →
    if i.val % 2 = 0 then σ i < σ ⟨i.val + 1, h⟩ else σ ⟨i.val + 1, h⟩ < σ i

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (IsAlternating σ) := by
  unfold IsAlternating; infer_instance

/-- The Euler zigzag number `E n`: the number of alternating permutations of `n` letters
(OEIS A000111: 1, 1, 1, 2, 5, 16, 61, ...). -/
def zigzag (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsAlternating σ)).card

end Mendonca2026


