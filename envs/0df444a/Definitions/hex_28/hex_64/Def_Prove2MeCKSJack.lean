-- Prove2me | Definitions.hex_28.hex_64.Def_Prove2MeCKSJack
-- name    : Prove2MeCKSJack
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:09:46.935787+00:00
-- url     : https://prove2.me/theorems/28645e92-93d6-5d06-b2cf-778490bfe8c7
-- title:
--   Normalized Jack differences outside the source Schur semiring — definitions
-- statement:
--   Partitions, monomial sums and power sums use the stable Hall characterization. The Jack weight uses the reciprocal of the authors’ parameter. The source at parameter one is the Jacobi–Trudi Schur family. The semiring is closed under addition and multiplication and includes nonnegative real constants for scaling.
-- source:
--   Chen, Khare and Sahi, Majorization via positivity of Jack and Macdonald polynomial differences, Conjecture 4, equation (4.5), https://arxiv.org/html/2509.19649v2#S4.SS2

import Mathlib

namespace Prove2MeCKSJack

open scoped BigOperators

abbrev Part := List ℕ
abbrev Vars (n : ℕ) := Fin n → ℝ
abbrev FunctionFamily (n : ℕ) := Part → Vars n → ℝ

def Partition (p : Part) : Prop :=
  p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 < x

def Dominates (p q : Part) : Prop :=
  p.sum=q.sum ∧ ∀ k : ℕ, (q.take k).sum ≤ (p.take k).sum

def Shape (d : ℕ) (p : Part) : Prop :=
  Partition p ∧ p.sum=d

noncomputable def monomial {n : ℕ} (p : Part) (x : Vars n) : ℝ := by
  classical
  let orders := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ =>
    fun i : Fin n => p.getD (σ i).val 0)
  exact ∑ a ∈ orders, ∏ i, (x i)^(a i)

noncomputable def powerSum {n : ℕ} (p : Part) (x : Vars n) : ℝ :=
  (p.map fun k => ∑ i, (x i)^k).prod

def multiplicityFactor (p : Part) : ℕ :=
  ∏ j ∈ Finset.range (p.sum+1), j^(p.count j)*(p.count j).factorial

def HallFamily (n d : ℕ) (weight : Part → ℝ) (F : FunctionFamily n) : Prop :=
  ∃ M B : Part → Part →₀ ℝ,
    (∀ p, Shape d p →
      M p p=1 ∧
      (∀ q, M p q≠0 → Shape d q ∧ Dominates p q) ∧
      (∀ q, B p q≠0 → Shape d q) ∧
      ∀ x, F p x=(∑ q ∈ (M p).support, M p q*monomial q x) ∧
        F p x=(∑ q ∈ (B p).support, B p q*powerSum q x)) ∧
    ∀ p q, Shape d p → Shape d q → p≠q →
      (∑ a ∈ (B p).support, B p a*B q a*weight a)=0

noncomputable def normalized {n : ℕ} (f : Vars n → ℝ) : Vars n → ℝ :=
  fun x => f x/f (fun _ => 1)

def Generator {n : ℕ} (f : FunctionFamily n) : Set (Vars n → ℝ) :=
  {g | (∃ c : ℝ, 0 ≤ c ∧ g=fun _ => c) ∨
    (∃ p, Partition p ∧ p.length ≤ n ∧ g=normalized (f p)) ∨
    ∃ p q, Partition p ∧ Partition q ∧ p.length ≤ n ∧ q.length ≤ n ∧
      Dominates p q ∧ g=normalized (f p)-normalized (f q)}

def InSemiring {n : ℕ} (f : FunctionFamily n) (g : Vars n → ℝ) : Prop :=
  g ∈ Subsemiring.closure (Generator f)

noncomputable def jackWeight (τ : ℝ) (p : Part) : ℝ :=
  (multiplicityFactor p : ℝ)*(1/τ)^p.length

noncomputable def completeSymmetric {n : ℕ} (x : Vars n) (d : ℤ) : ℝ :=
  if d < 0 then 0 else
    ∑ a : Fin n → Fin (d.toNat+1),
      if (∑ i, (a i).val)=d.toNat then ∏ i, (x i)^(a i).val else 0

noncomputable def schur {n : ℕ} (p : Part) (x : Vars n) : ℝ :=
  (Matrix.of (fun i j : Fin p.length => completeSymmetric x
    ((p.getD i.val 0 : ℤ)+(j.val : ℤ)-(i.val : ℤ)))).det

def Outside {n : ℕ} (F : FunctionFamily n) : Prop :=
  0 < F [3,2] (fun _ => 1) ∧ 0 < F [3,1,1] (fun _ => 1) ∧
    ¬ InSemiring (@schur n) (normalized (F [3,2])-normalized (F [3,1,1]))

end Prove2MeCKSJack


