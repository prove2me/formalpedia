-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P74.classical_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:20.25106+00:00
-- url     : https://prove2.me/submissions/a86c7e65-8e6c-431e-9f2a-5c176fd6f9f9

import Definitions.hex_a5.hex_63.Def_QAlgorithms_Papers_Independent_Intakethird100_P74
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
open Matrix

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P74

private theorem broad_classicalKraus_single {X Y Z : Type}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : X → Y → Z → ℝ) (s : X × Y × Z) :
    classicalKraus p s = Matrix.single s.2 s.1 (Real.sqrt (p s.1 s.2.1 s.2.2) : ℂ) := by
  ext o a
  simp [classicalKraus, Matrix.single_apply, eq_comm]

private theorem broad_classicalKraus_gram {X Y Z : Type}
    [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 ≤ p x y z) (s : X × Y × Z) :
    (classicalKraus p s)ᴴ * classicalKraus p s =
      Matrix.single s.1 s.1 (p s.1 s.2.1 s.2.2 : ℂ) := by
  rw [broad_classicalKraus_single, Matrix.conjTranspose_single,
    Complex.star_def, Complex.conj_ofReal, Matrix.single_mul_single_same,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hp _ _ _)]

private theorem broad_classicalKraus_action {X Y Z : Type}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 ≤ p x y z)
    (s : X × Y × Z) (rho : Matrix X X ℂ) :
    classicalKraus p s * rho * (classicalKraus p s)ᴴ =
      Matrix.single s.2 s.2 (rho s.1 s.1 * (p s.1 s.2.1 s.2.2 : ℂ)) := by
  rw [broad_classicalKraus_single, Matrix.conjTranspose_single,
    Complex.star_def, Complex.conj_ofReal, Matrix.single_mul_mul_single]
  congr 1
  calc
    _ = rho s.1 s.1 * ((Real.sqrt (p s.1 s.2.1 s.2.2) : ℂ) *
      (Real.sqrt (p s.1 s.2.1 s.2.2) : ℂ)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp _ _ _)]

private theorem broad_classical_normalized {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 ≤ p x y z)
    (hnorm : ∀ x, ∑ y, ∑ z, p x y z = 1) : IsKrausFamily (classicalKraus p) := by
  unfold IsKrausFamily
  simp only [broad_classicalKraus_gram p hp, Fintype.sum_prod_type]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.sum_apply, Matrix.single_apply, ← Complex.ofReal_sum, hnorm]
  · simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, hab, ite_and]

private theorem broad_classical_action {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 ≤ p x y z) (rho : Matrix X X ℂ) :
    krausApply (classicalKraus p) rho = classicalEmbedding p rho := by
  unfold krausApply
  simp only [broad_classicalKraus_action p hp, Fintype.sum_prod_type]
  ext ⟨ay, az⟩ ⟨byy, bz⟩
  by_cases hy : ay = byy <;> by_cases hz : az = bz <;>
    simp [Matrix.sum_apply, Matrix.single_apply, classicalEmbedding, ite_and, hy, hz]


private theorem broad_classical_dilation_gram {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → Y → Z → ℝ) :
    (classicalDilation p)ᴴ * classicalDilation p =
      ∑ s, (classicalKraus p s)ᴴ * classicalKraus p s := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ o : Y × Z, ∑ s : X × Y × Z,
    star (classicalKraus p s o a) * classicalKraus p s o b) =
      ∑ s : X × Y × Z, ∑ o : Y × Z,
        star (classicalKraus p s o a) * classicalKraus p s o b
  exact Finset.sum_comm

private theorem broad_classical_dilation_trace {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → Y → Z → ℝ) (rho : Matrix X X ℂ) :
    traceRight (classicalDilation p * rho * (classicalDilation p)ᴴ) =
      krausApply (classicalKraus p) rho := by
  ext a b
  simp only [traceRight, krausApply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

theorem solution {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty X]
    (p : X → Y → Z → ℝ) (hp : ∀ x y z, 0 ≤ p x y z)
    (hnorm : ∀ x, ∑ y, ∑ z, p x y z = 1) :
    IsKrausFamily (classicalKraus p) ∧
    IsChannel (classicalEmbedding p) ∧
    (classicalDilation p)ᴴ * classicalDilation p = 1 ∧
    (∀ rho : Matrix X X ℂ, IsDensityMatrix rho →
      krausApply (classicalKraus p) rho = classicalEmbedding p rho ∧
      traceRight (classicalDilation p * rho * (classicalDilation p)ᴴ) =
        classicalEmbedding p rho) := by
  have hK := broad_classical_normalized p hp hnorm
  refine ⟨hK, ?_, ?_, ?_⟩
  · let e : Fin (Fintype.card (X × Y × Z)) ≃ X × Y × Z :=
      (Fintype.equivFin (X × Y × Z)).symm
    refine ⟨Fintype.card (X × Y × Z), fun j => classicalKraus p (e j), ?_, ?_⟩
    · change (∑ j, (classicalKraus p (e j))ᴴ * classicalKraus p (e j)) = 1
      exact (e.sum_comp (fun s => (classicalKraus p s)ᴴ * classicalKraus p s)).trans hK
    · intro rho
      rw [← broad_classical_action p hp rho]
      exact (e.sum_comp (fun s => classicalKraus p s * rho * (classicalKraus p s)ᴴ)).symm
  · rw [broad_classical_dilation_gram]
    exact hK
  · intro rho _
    exact ⟨broad_classical_action p hp rho,
      (broad_classical_dilation_trace p rho).trans (broad_classical_action p hp rho)⟩

