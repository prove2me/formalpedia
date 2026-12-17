-- Prove2me | solution 1 for RealTsirelson.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:20:32.567655+00:00
-- url     : https://prove2.me/submissions/db4c3e6d-c591-4f1c-b0e3-b7f3a03d941e

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix

open RealTsirelson

private lemma rt16_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt16_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt16_apply, RealQT.I2, RealQT.J2]

private lemma rt16_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt16_apply, RealQT.I2, RealQT.J2]

private lemma rt16_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt16_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt16_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt16_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt16_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt16_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt16_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt16_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt16_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt16_apply, rt16_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt16_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt16_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt16_10] using this

private lemma rt16_Jd {ι : Type*} [DecidableEq ι] :
    Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt16_apply]
  by_cases hab : a = b
  · subst hab
    simp [Jd, Matrix.kroneckerMap_apply]
  · simp [Jd, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

/-- **Lemma 16** (arXiv:2610.06767v1, p. 28). For a unitary representation `U` of a group `G`,
the realification `Γ` restricts to a bijection from the complex fixed-point algebra `𝔄^G_ℂ` onto
the real fixed-point algebra `𝔄^{G,J}_ℝ`, and it is a real `∗`-algebra homomorphism: additive,
real-homogeneous, multiplicative, unital, and `Γ(X†) = Γ(X)ᵀ` (adjoint on the source, transpose on
the target). -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) :
    Set.BijOn RealQT.stdMap (fixedC U) (fixedR U) ∧
      (∀ X Y : Matrix ι ι ℂ, RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y) ∧
      (∀ (c : ℝ) (X : Matrix ι ι ℂ), RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X) ∧
      (∀ X Y : Matrix ι ι ℂ, RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y) ∧
      RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 ∧
      ∀ X : Matrix ι ι ℂ, RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  -- conjugation by `O(g)` and by `J_d` on the image of `Γ`
  have hconjO : ∀ (g : G) (X : Matrix ι ι ℂ), orthRep U g * RealQT.stdMap X * (orthRep U g)ᵀ =
      RealQT.stdMap ((U g : Matrix ι ι ℂ) * X * star (U g : Matrix ι ι ℂ)) := by
    intro g X
    rw [orthRep, ← rt16_conjTranspose, rt16_mul, rt16_mul, Matrix.star_eq_conjTranspose]
  have hconjJ : ∀ X : Matrix ι ι ℂ, Jd ι * RealQT.stdMap X * (Jd ι)ᵀ = RealQT.stdMap X := by
    intro X
    rw [rt16_Jd, ← rt16_conjTranspose, ← rt16_mul, ← rt16_mul]
    congr 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    simp
  refine ⟨⟨?_, ?_, ?_⟩, rt16_add, rt16_smul, rt16_mul, rt16_one, rt16_conjTranspose⟩
  · -- `Γ` maps `𝔄^G_ℂ` into `𝔄^{G,J}_ℝ`
    intro X hX
    refine ⟨fun g => ?_, hconjJ X⟩
    rw [hconjO, hX g]
  · -- injectivity
    intro X _ Y _ h
    exact rt16_injective h
  · -- surjectivity onto `𝔄^{G,J}_ℝ`
    intro Y hY
    obtain ⟨hg, hJ⟩ := hY
    have hJm : ∀ (i j : Fin 2) (a b : ι),
        (Jd ι * Y) (i, a) (j, b) = ∑ k : Fin 2, RealQT.J2 i k * Y (k, a) (j, b) := by
      intro i j a b
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Jd, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ite_mul, Finset.sum_ite_eq]
    have hmJ : ∀ (i j : Fin 2) (a b : ι),
        (Y * Jd ι) (i, a) (j, b) = ∑ k : Fin 2, Y (i, a) (k, b) * RealQT.J2 k j := by
      intro i j a b
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Jd, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, Finset.sum_ite_eq']
    have hTJ : (Jd ι)ᵀ * Jd ι = 1 := by
      rw [rt16_Jd, ← rt16_conjTranspose, ← rt16_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      simp [rt16_one]
    have hcomm : Jd ι * Y = Y * Jd ι := by
      calc Jd ι * Y = Jd ι * Y * ((Jd ι)ᵀ * Jd ι) := by rw [hTJ, Matrix.mul_one]
        _ = (Jd ι * Y * (Jd ι)ᵀ) * Jd ι := by simp only [Matrix.mul_assoc]
        _ = Y * Jd ι := by rw [hJ]
    have e1 : ∀ a b : ι, Y (0, a) (1, b) = -Y (1, a) (0, b) := by
      intro a b
      have := congrFun (congrFun hcomm (0, a)) (0, b)
      rw [hJm, hmJ] at this
      simp [RealQT.J2] at this
      linarith
    have e2 : ∀ a b : ι, Y (1, a) (1, b) = Y (0, a) (0, b) := by
      intro a b
      have := congrFun (congrFun hcomm (0, a)) (1, b)
      rw [hJm, hmJ] at this
      simp [RealQT.J2] at this
      linarith
    let X : Matrix ι ι ℂ := fun a b => ⟨Y (0, a) (0, b), Y (1, a) (0, b)⟩
    have hXY : RealQT.stdMap X = Y := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [rt16_apply]
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp [RealQT.I2, RealQT.J2, X, e1, e2]
    refine ⟨X, fun g => ?_, hXY⟩
    apply rt16_injective
    rw [← hconjO, hXY, hg g]
