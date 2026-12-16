-- Prove2me | Definitions.hex_8e.hex_e7.Def_CVQC_QuantumCircuits_f0bae81584
-- name    : CVQC_QuantumCircuits_f0bae81584
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:50:49.945579+00:00
-- url     : https://prove2.me/theorems/8ee7b383-abaa-5964-9849-2ecffcfdd32d
-- title:
--   Labeled quantum ensembles and independent product hybrids
-- statement:
--   A finite labeled quantum ensemble assigns a classical label and an unnormalized state vector to each branch. Its mass is the sum of squared branch norms. A test acts by a positive operator between zero and the identity for each label. For independent tensor factors of mass one, contracting a joint test against the other factors gives a valid test on the remaining factor.
--
--   For sequences $P$ and $Q$ of such ensembles, suppose replacing $P_i$ by $Q_i$ decreases the expectation of any local bounded test by at most $\varepsilon_i$. Then for every joint bounded test $M$,
--
--   $$\operatorname{Eval}(Q,M)\geq \operatorname{Eval}(P,M)-\sum_i \varepsilon_i.$$
--
--   The same definitions give invariance under reindexing the classical branches. This is the finite independent-register hybrid used in the verification proof.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_IndependentEnsembleHybrid.lean#L14-L265

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring



set_option autoImplicit false

namespace QSampVerif.IndependentEnsembleHybrid

open scoped Matrix ComplexOrder Classical

noncomputable section

variable {X Y I J A B : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- A finite ensemble of unnormalized states carrying classical labels.
The squared norms include the probabilities of all classical branches. -/
structure Ensemble (X A I : Type*) where
  label : I → A
  vec : I → X → ℂ

def Ensemble.mass (e : Ensemble X A I) : ℂ := ∑ i, ∑ x, star (e.vec i x) * e.vec i x

def IsEffect (P : Matrix X X ℂ) : Prop := P.PosSemidef ∧ (1 - P).PosSemidef

def quad (P : Matrix X X ℂ) (v : X → ℂ) : ℂ := star v ⬝ᵥ (P *ᵥ v)

/-- Test a classical label and its associated quantum register. -/
def Ensemble.evaluate (e : Ensemble X A I) (test : A → Matrix X X ℂ) : ℝ :=
  (∑ i, quad (test (e.label i)) (e.vec i)).re

def Ensemble.tensor (p : Ensemble X A I) (q : Ensemble Y B J) : Ensemble (X × Y) (A × B) (I × J) :=
  ⟨fun i => (p.label i.1, q.label i.2), fun i x => p.vec i.1 x.1 * q.vec i.2 x.2⟩

private def tensoredWith (v : Y → ℂ) : Matrix (X × Y) X ℂ :=
  Matrix.of fun z x => if z.1 = x then v z.2 else 0

omit [Fintype Y] in
private theorem tensoredWith_apply (u : X → ℂ) (v : Y → ℂ) :
    (tensoredWith v) *ᵥ u = fun z => u z.1 * v z.2 := by
  classical
  funext z
  simp only [Matrix.mulVec, dotProduct, tensoredWith, Matrix.of_apply]
  rw [Finset.sum_eq_single z.1]
  · rw [if_pos rfl, mul_comm]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), zero_mul]
  · simp

private theorem tensoredWith_gram (v : Y → ℂ) :
    (tensoredWith (X := X) v)ᴴ * tensoredWith v =
      (∑ y, star (v y) * v y) • (1 : Matrix X X ℂ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensoredWith, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_one, Finset.sum_eq_single i]
    · simp only [if_true]
    · intro z _ hz
      simp only [if_neg hz, star_zero, zero_mul, Finset.sum_const_zero]
    · simp
  · rw [if_neg h, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases ha : a = i
    · subst a
      rw [if_neg h, mul_zero]
    · rw [if_neg ha, star_zero, zero_mul]

private theorem quad_tensored (P : Matrix (X × Y) (X × Y) ℂ) (u : X → ℂ) (v : Y → ℂ) :
    quad P (fun z => u z.1 * v z.2) = quad ((tensoredWith v)ᴴ * P * tensoredWith v) u := by
  rw [← tensoredWith_apply u v]
  simp only [quad, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- Contract a joint test against the other register's labeled ensemble. The
result tests only the selected register and its own label. -/
def localEffect (e : Ensemble Y B J) (test : A × B → Matrix (X × Y) (X × Y) ℂ) (a : A) : Matrix X X ℂ :=
  ∑ j, (tensoredWith (e.vec j))ᴴ * test (a, e.label j) * tensoredWith (e.vec j)

/-- Contraction preserves the effect interval when the other ensemble has
unit total mass. -/
theorem localEffect_isEffect (e : Ensemble Y B J) (he : e.mass = 1)
    (test : A × B → Matrix (X × Y) (X × Y) ℂ) (hTest : ∀ a, IsEffect (test a)) :
    ∀ a, IsEffect (localEffect e test a) := by
  classical
  intro a
  have hNorm : (∑ j, (tensoredWith (X := X) (e.vec j))ᴴ * tensoredWith (e.vec j)) = 1 := by
    simp only [tensoredWith_gram, ← Finset.sum_smul, show (∑ j, ∑ y, star (e.vec j y) * e.vec j y) = 1 from he,
      one_smul]
  constructor
  · apply Matrix.posSemidef_sum
    intro j _
    exact Matrix.PosSemidef.conjTranspose_mul_mul_same (hTest (a, e.label j)).1 _
  · change ((1 : Matrix X X ℂ) - ∑ j, (tensoredWith (e.vec j))ᴴ * test (a, e.label j) *
      tensoredWith (e.vec j)).PosSemidef
    rw [← hNorm, ← Finset.sum_sub_distrib]
    apply Matrix.posSemidef_sum
    intro j _
    have hP := Matrix.PosSemidef.conjTranspose_mul_mul_same (hTest (a, e.label j)).2 (tensoredWith (e.vec j))
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using hP

private theorem quad_sum (U : I → Matrix X X ℂ) (v : X → ℂ) :
    quad (∑ i, U i) v = ∑ i, quad (U i) v := by
  simp only [quad, Matrix.sum_mulVec, dotProduct_sum]

/-- Testing the full product has exactly the same expectation as testing one
ensemble with the contracted local effect. -/
theorem evaluate_tensor (p : Ensemble X A I) (q : Ensemble Y B J)
    (test : A × B → Matrix (X × Y) (X × Y) ℂ) :
    (p.tensor q).evaluate test = p.evaluate (localEffect q test) := by
  unfold Ensemble.evaluate
  apply congrArg Complex.re
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Ensemble.tensor, localEffect, quad_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact quad_tensored (test (p.label i, q.label j)) (p.vec i) (q.vec j)

variable {I' : Type*} [Fintype I']

/-- A one-sided bound for every local bounded test survives adjoining an
independent ensemble and applying any joint bounded test. -/
theorem tensor_replace_left (p : Ensemble X A I) (p' : Ensemble X A I') (q : Ensemble Y B J)
    (hq : q.mass = 1) (ε : ℝ)
    (hLocal : ∀ test : A → Matrix X X ℂ, (∀ a, IsEffect (test a)) →
      p.evaluate test - ε ≤ p'.evaluate test)
    (test : A × B → Matrix (X × Y) (X × Y) ℂ) (hTest : ∀ a, IsEffect (test a)) :
    (p.tensor q).evaluate test - ε ≤ (p'.tensor q).evaluate test := by
  rw [evaluate_tensor, evaluate_tensor]
  exact hLocal (localEffect q test) (localEffect_isEffect q hq test hTest)

private theorem quad_submatrix_equiv (e : Y ≃ X) (P : Matrix X X ℂ) (u : X → ℂ) :
    quad (P.submatrix e e) (u ∘ e) = quad P u := by
  unfold quad
  rw [Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e) ∘ e.symm = u := funext fun x => congrArg u (e.apply_symm_apply x)
  rw [hu]
  exact comp_equiv_dotProduct_comp_equiv (star u) (P *ᵥ u) e

private theorem tensor_evaluate_swap (p : Ensemble X A I) (q : Ensemble Y B J)
    (test : A × B → Matrix (X × Y) (X × Y) ℂ) :
    (p.tensor q).evaluate test = (q.tensor p).evaluate (fun a =>
      (test a.swap).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X)) := by
  unfold Ensemble.evaluate
  apply congrArg Complex.re
  rw [← (Equiv.prodComm J I).sum_comp (fun i => quad (test ((p.tensor q).label i)) ((p.tensor q).vec i))]
  apply Finset.sum_congr rfl
  intro i _
  have hVec : (q.tensor p).vec i = ((p.tensor q).vec (Equiv.prodComm J I i)) ∘ Equiv.prodComm Y X := by
    funext x
    exact mul_comm _ _
  rw [hVec, quad_submatrix_equiv]
  rfl

/-- An independent earlier register also preserves a local bound when the
later register is substituted. -/
theorem tensor_replace_right (p : Ensemble Y B J) (q : Ensemble X A I) (q' : Ensemble X A I')
    (hp : p.mass = 1) (ε : ℝ)
    (hLocal : ∀ test : A → Matrix X X ℂ, (∀ a, IsEffect (test a)) →
      q.evaluate test - ε ≤ q'.evaluate test)
    (test : B × A → Matrix (Y × X) (Y × X) ℂ) (hTest : ∀ a, IsEffect (test a)) :
    (p.tensor q).evaluate test - ε ≤ (p.tensor q').evaluate test := by
  let _ : DecidableEq (Y × X) := Classical.decEq _
  let _ : DecidableEq (X × Y) := Classical.decEq _
  let e := Equiv.prodComm X Y
  let reversed (a : A × B) := (test a.swap).submatrix e e
  have hEffect (a : A × B) : IsEffect (reversed a) := by
    refine ⟨(hTest a.swap).1.submatrix _, ?_⟩
    have hComp : (1 - test a.swap).submatrix e e = 1 - reversed a := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, e.injective.eq_iff, reversed]
    exact (congrArg (fun M : Matrix (X × Y) (X × Y) ℂ => M.PosSemidef) hComp).mp
      ((hTest a.swap).2.submatrix e)
  rw [tensor_evaluate_swap p q, tensor_evaluate_swap p q']
  exact tensor_replace_left q q' p hp ε hLocal reversed hEffect

private theorem tensor_mass (p : Ensemble X A I) (q : Ensemble Y B J) :
    (p.tensor q).mass = p.mass * q.mass := by
  unfold Ensemble.mass
  rw [Fintype.sum_prod_type]
  simp only [Ensemble.tensor]
  simp_rw [Fintype.sum_prod_type (α₁ := X) (α₂ := Y)]
  have reorder (a b : ℂ) : star (a * b) * (a * b) = (star a * a) * (star b * b) := by
    rw [star_mul]
    ring
  simp_rw [reorder, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

universe u

/-- The iterated product of an ordered family of identical types. -/
def Power (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × Power X n

instance (X : Type u) [Fintype X] (n : ℕ) : Fintype (Power X n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (X × Power X n))

instance (X : Type u) : Unique (Power X 0) := inferInstanceAs (Unique PUnit)

/-- Sequential independent preparation keeps one labeled output per attempt. -/
def Ensemble.sequence : (n : ℕ) → (Fin n → Ensemble X A I) → Ensemble (Power X n) (Power A n) (Power I n)
  | 0, _ => ⟨fun _ => PUnit.unit, fun _ _ => 1⟩
  | n + 1, e => (e 0).tensor (sequence n (e ∘ Fin.succ))

theorem sequence_mass (n : ℕ) (e : Fin n → Ensemble X A I) (he : ∀ i, (e i).mass = 1) :
    (Ensemble.sequence n e).mass = 1 := by
  induction n with
  | zero => simp [Ensemble.sequence, Ensemble.mass]
  | succ n ih =>
    change ((e 0).tensor (Ensemble.sequence n (e ∘ Fin.succ))).mass = 1
    have hTail := ih (e ∘ Fin.succ) (fun i => he i.succ)
    rw [tensor_mass, he, hTail, one_mul]

/-- Replacing independently generated registers one at a time loses at most
the sum of the local one-sided errors under any overall bounded test. -/
theorem sequence_replace_lower (n : ℕ) (p : Fin n → Ensemble X A I) (q : Fin n → Ensemble X A I')
    (ε : Fin n → ℝ) (hp : ∀ i, (p i).mass = 1) (hq : ∀ i, (q i).mass = 1)
    (hLocal : ∀ (i : Fin n) (test : A → Matrix X X ℂ), (∀ a, IsEffect (test a)) →
      (p i).evaluate test - ε i ≤ (q i).evaluate test)
    (test : Power A n → Matrix (Power X n) (Power X n) ℂ) (hTest : ∀ a, IsEffect (test a)) :
    (Ensemble.sequence n p).evaluate test - ∑ i, ε i ≤ (Ensemble.sequence n q).evaluate test := by
  induction n with
  | zero => simp [Ensemble.sequence, Ensemble.evaluate]
  | succ n ih =>
    let tail := Ensemble.sequence n (p ∘ Fin.succ)
    let tail' := Ensemble.sequence n (q ∘ Fin.succ)
    have hTail : tail.mass = 1 := sequence_mass _ _ (fun i => hp i.succ)
    have hFirst := tensor_replace_left (p 0) (q 0) tail hTail (ε 0) (hLocal 0) test hTest
    have hRest := tensor_replace_right (q 0) tail tail' (hq 0) (∑ i : Fin n, ε i.succ)
      (fun F hF => ih (p ∘ Fin.succ) (q ∘ Fin.succ) (ε ∘ Fin.succ) (fun i => hp i.succ)
        (fun i => hq i.succ) (fun i => hLocal i.succ) F hF) test hTest
    rw [Fin.sum_univ_succ]
    change ((p 0).tensor tail).evaluate test - (ε 0 + ∑ i : Fin n, ε i.succ) ≤
      ((q 0).tensor tail').evaluate test
    linarith only [hFirst, hRest]

theorem quad_smul (P : Matrix X X ℂ) (c : ℂ) (v : X → ℂ) :
    quad P (c • v) = (star c * c) * quad P v := by
  simp only [quad, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_left_comm c (star c) _

theorem Ensemble.evaluate_one (e : Ensemble X A I) : e.evaluate (fun _ => 1) = e.mass.re := by
  simp only [Ensemble.evaluate, Ensemble.mass, quad, Matrix.one_mulVec, dotProduct, Pi.star_apply]

theorem Ensemble.mass_real (e : Ensemble X A I) : (e.mass.re : ℂ) = e.mass := by
  have hNorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  simp only [Ensemble.mass, hNorm, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_sum]

/-- A change of classical branch coordinates preserves the whole ensemble. -/
def Ensemble.reindex (o : I' ≃ I) (e : Ensemble X A I) : Ensemble X A I' := ⟨e.label ∘ o, e.vec ∘ o⟩

theorem Ensemble.reindex_mass (o : I' ≃ I) (e : Ensemble X A I) : (e.reindex o).mass = e.mass :=
  o.sum_comp (fun i => ∑ x, star (e.vec i x) * e.vec i x)

theorem Ensemble.reindex_evaluate (o : I' ≃ I) (e : Ensemble X A I) (test : A → Matrix X X ℂ) :
    (e.reindex o).evaluate test = e.evaluate test :=
  congrArg Complex.re (o.sum_comp (fun i => quad (test (e.label i)) (e.vec i)))

end

end QSampVerif.IndependentEnsembleHybrid


