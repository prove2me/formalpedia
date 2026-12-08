-- Prove2me | Definitions.hex_7c.hex_00.Def_Prove2MeBigDescentSchurPositivity
-- name    : Prove2MeBigDescentSchurPositivity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:34:05.890634+00:00
-- url     : https://prove2.me/theorems/7c00aef3-dd3e-5d8b-866e-dee2f2858986
-- title:
--   Elizalde–Rivera–Zhuang Schur positivity for big descents in increasing-pattern avoidance — definitions
-- statement:
--   The fundamental polynomial sums all weakly increasing variable choices with strict increases at every big descent. A Schur polynomial is the content-generating polynomial of semistandard tableaux of its given shape.
-- source:
--   Elizalde, Rivera and Zhuang, Counting Pattern-Avoiding Permutations by Big Descents, Conjecture 4.9, https://arxiv.org/abs/2408.15111

import Mathlib

namespace Prove2MeBigDescentSchurPositivity

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def AvoidsIncreasing {n : ℕ} (p : Perm n) (m : ℕ) : Prop :=
  ¬ ∃ pos : Fin m ↪o Fin n, StrictMono (fun i => p (pos i))

noncomputable def fundamental {n : ℕ} (p : Perm n) (q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin q => Monotone f ∧
      ∀ i j : Fin n, j.val=i.val+1 → (p j).val+1 < (p i).val → f i < f j),
    ∏ i : Fin n, MvPolynomial.X (f i)

noncomputable def enumerator (n m q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : Perm n => AvoidsIncreasing p m), fundamental p q

def IsPartition (n : ℕ) (shape : List ℕ) : Prop :=
  shape.sum=n ∧ (∀ x ∈ shape, 0 < x) ∧ shape.Pairwise (fun a b => b ≤ a)

abbrev Cell (shape : List ℕ) := Σ i : Fin shape.length, Fin (shape.get i)

def Semistandard {q : ℕ} (shape : List ℕ) (f : Cell shape → Fin q) : Prop :=
  (∀ x y : Cell shape, x.1=y.1 → x.2.val < y.2.val → f x ≤ f y) ∧
  ∀ x y : Cell shape, x.2.val=y.2.val → x.1 < y.1 → f x < f y

noncomputable def schur (shape : List ℕ) (q : ℕ) : MvPolynomial (Fin q) ℕ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (Semistandard shape : (Cell shape → Fin q) → Prop),
    ∏ x : Cell shape, MvPolynomial.X (f x)

end Prove2MeBigDescentSchurPositivity


