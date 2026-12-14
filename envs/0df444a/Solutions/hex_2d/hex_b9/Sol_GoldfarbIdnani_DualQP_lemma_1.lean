-- Prove2me | solution 1 for GoldfarbIdnani.DualQP.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:58:48.212767+00:00
-- url     : https://prove2.me/submissions/af333e34-8579-4e9d-9272-efea87983a5e

import Mathlib
import Definitions.hex_fc.hex_87.Def_GoldfarbIdnani_DualQP_QP
set_option autoImplicit false
namespace GoldfarbIdnani.DualQP

open Matrix

lemma pd_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (G *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa using (hG.dotProduct_mulVec_pos hx).le

lemma pd_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ)
    (h : x ⬝ᵥ (G *ᵥ x) ≤ 0) : x = 0 := by
  by_contra hx
  have := hG.dotProduct_mulVec_pos hx
  simp at this
  linarith

lemma Nmat_mulVec {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (v : A → ℝ) :
    Nmat C A *ᵥ v = ∑ j, v j • normal C j := by
  ext k
  simp [mulVec, dotProduct, Nmat, normal, Finset.sum_apply, mul_comm]

lemma Nmat_inj {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {A : Finset (Fin m)} (hA : LinIndep C A) :
    Function.Injective (Nmat C A).mulVec := by
  intro v w h
  have h' : Nmat C A *ᵥ v = Nmat C A *ᵥ w := h
  have h1 : Nmat C A *ᵥ (v - w) = 0 := by rw [mulVec_sub, h']; simp
  rw [Nmat_mulVec] at h1
  have := Fintype.linearIndependent_iff.mp hA (v - w) h1
  funext i
  have := this i
  simpa [sub_eq_zero] using this

lemma M_posdef {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    ((Nmat C A)ᵀ * G⁻¹ * Nmat C A).PosDef := by
  have := hG.inv.conjTranspose_mul_mul_same (Nmat_inj hA)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma H_eq {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    Hmat G C A *ᵥ g = G⁻¹ *ᵥ (g - Nmat C A *ᵥ (Nstar G C A *ᵥ g)) := by
  simp only [Hmat, Nstar, Matrix.sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]

lemma NtH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (g : Fin n → ℝ) :
    (Nmat C A)ᵀ *ᵥ (Hmat G C A *ᵥ g) = 0 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have hMM : ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  have key : (Nmat C A)ᵀ * G⁻¹ * Nmat C A * Nstar G C A = (Nmat C A)ᵀ * G⁻¹ := by
    simp only [Nstar]
    calc _ = ((Nmat C A)ᵀ * G⁻¹ * Nmat C A * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹) *
          ((Nmat C A)ᵀ * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMM, Matrix.one_mul]
  rw [H_eq, mulVec_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, key]
  simp

lemma GH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    G *ᵥ (Hmat G C A *ᵥ g) = g - Nmat C A *ᵥ (Nstar G C A *ᵥ g) := by
  rw [H_eq, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
  simp

lemma sym_dot {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hGT : Gᵀ = G := by
    have := hG.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec]
  conv_lhs => rw [← hGT, vecMul_transpose]
  rw [dotProduct_comm]

lemma f_add {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a x d : Fin n → ℝ) :
    f a G (x + d) = f a G x + grad a G x ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (G *ᵥ d)) := by
  have := sym_dot hG x d
  simp only [f, grad, dotProduct_add, add_dotProduct, mulVec_add]
  linarith [this, dotProduct_comm (G *ᵥ x) d]

lemma slack_add {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x d : Fin n → ℝ)
    (i : Fin m) : slack C b (x + d) i = slack C b x i + normal C i ⬝ᵥ d := by
  simp [slack, dotProduct_add]; ring

lemma normal_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (i : A)
    (d : Fin n → ℝ) : normal C i ⬝ᵥ d = ((Nmat C A)ᵀ *ᵥ d) i := rfl

lemma Nu_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (u : A → ℝ)
    (d : Fin n → ℝ) : (Nmat C A *ᵥ u) ⬝ᵥ d = u ⬝ᵥ ((Nmat C A)ᵀ *ᵥ d) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

lemma Nstar_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    Nstar G C A * Nmat C A = 1 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  simpa only [Nstar, Matrix.mul_assoc] using this

lemma H_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (v : A → ℝ) :
    Hmat G C A *ᵥ (Nmat C A *ᵥ v) = 0 := by
  have h : Nstar G C A *ᵥ (Nmat C A *ᵥ v) = v := by
    rw [mulVec_mulVec, Nstar_N hG hA, one_mulVec]
  rw [H_eq, h, sub_self, mulVec_zero]

lemma Nplus_w {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (p : Fin m) (hp : p ∉ A) :
    Nmat C (insert p A) *ᵥ (fun j : (insert p A : Finset (Fin m)) =>
        if (j : Fin m) = p then (1:ℝ) else -(multVec G C A (normal C p) j))
      = normal C p - Nmat C A *ᵥ (Nstar G C A *ᵥ normal C p) := by
  ext k
  simp only [mulVec, dotProduct, Nmat, Pi.sub_apply]
  rw [Finset.sum_coe_sort (insert p A) (fun j => C k j *
      (if j = p then (1:ℝ) else -(multVec G C A (normal C p) j))), Finset.sum_insert hp]
  simp only [if_true]
  have h2 : ∑ x ∈ A, C k x * (if x = p then (1:ℝ) else -(multVec G C A (normal C p) x))
      = -∑ x : A, C k x * (Nstar G C A *ᵥ normal C p) x := by
    rw [← Finset.sum_coe_sort A (fun x => C k x * (if x = p then (1:ℝ) else -(multVec G C A (normal C p) x))), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hx : (x : Fin m) ≠ p := fun h => hp (h ▸ x.2)
    simp [hx, multVec, x.2]
  rw [h2]
  simp [normal]
  rfl

theorem main {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (A : Finset (Fin m)) (p : Fin m) (t : ℝ)
    (hG : G.PosDef) (hV : IsVTriple a G C b x A p) :
    let z := Hmat G C A *ᵥ normal C p
    let r := multVec G C A (normal C p)
    let xbar := x + t • z
    Hmat G C (insert p A) *ᵥ grad a G xbar = 0 ∧
    (∀ i ∈ A, slack C b xbar i = 0) ∧
    multVec G C (insert p A) (grad a G xbar) =
      dualStep (multVec G C (insert p A) (grad a G x)) r p t ∧
    slack C b xbar p = slack C b x p + t * (z ⬝ᵥ normal C p) := by
  intro z r xbar
  obtain ⟨hpA, hLI, hs, hact, hH, hu⟩ := hV
  have hLA : LinIndep C A := by
    unfold LinIndep
    exact hLI.comp (fun i : A => (⟨i, Finset.mem_insert_of_mem i.2⟩ : (insert p A : Finset (Fin m))))
      (fun i j h => Subtype.ext (Subtype.mk.inj h))
  set w : ↥(insert p A) → ℝ := fun j =>
        if (j : Fin m) = p then (1:ℝ) else -(multVec G C A (normal C p) j) with hw
  have hNw : Nmat C (insert p A) *ᵥ w = G *ᵥ z := by
    rw [hw, Nplus_w G C A p hpA, GH hG C A]
  have hgrad : grad a G xbar = grad a G x + t • (Nmat C (insert p A) *ᵥ w) := by
    rw [hNw]
    simp only [grad, xbar, mulVec_add, mulVec_smul]
    abel
  have hNz : (Nmat C A)ᵀ *ᵥ z = 0 := NtH hG hLA _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgrad, mulVec_add, mulVec_smul, hH, H_N hG hLI]
    simp
  · intro i hi
    have h1 := normal_dot C A ⟨i, hi⟩ z
    rw [hNz] at h1
    simp only [xbar, slack_add, hact i hi, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul]
    rw [h1]; simp
  · rw [hgrad]
    funext i
    have hmv : Nstar G C (insert p A) *ᵥ (grad a G x + t • (Nmat C (insert p A) *ᵥ w))
        = Nstar G C (insert p A) *ᵥ grad a G x + t • w := by
      rw [mulVec_add, mulVec_smul, mulVec_mulVec, Nstar_N hG hLI, one_mulVec]
    by_cases hi : i ∈ insert p A
    · simp only [multVec, dif_pos hi, hmv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dualStep]
      by_cases hip : i = p
      · subst hip; simp [hw]
      · have hiA : i ∈ A := by simpa [hip] using hi
        simp [hip, hw, r, multVec, hiA, sub_eq_add_neg]
    · have hiA : i ∉ A := fun h => hi (Finset.mem_insert_of_mem h)
      have hip : i ≠ p := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      simp [multVec, hi, hiA, hip, dualStep, r]
  · simp only [xbar, slack_add, dotProduct_smul, smul_eq_mul, smul_dotProduct, z]
    rw [dotProduct_comm (normal C p)]

end GoldfarbIdnani.DualQP

open Matrix
theorem solution {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (A : Finset (Fin m)) (p : Fin m) (t : ℝ)
    (hG : G.PosDef) (hV : GoldfarbIdnani.DualQP.IsVTriple a G C b x A p) :
    let z := GoldfarbIdnani.DualQP.Hmat G C A *ᵥ GoldfarbIdnani.DualQP.normal C p
    let r := GoldfarbIdnani.DualQP.multVec G C A (GoldfarbIdnani.DualQP.normal C p)
    let xbar := x + t • z
    GoldfarbIdnani.DualQP.Hmat G C (insert p A) *ᵥ GoldfarbIdnani.DualQP.grad a G xbar = 0 ∧
    (∀ i ∈ A, GoldfarbIdnani.DualQP.slack C b xbar i = 0) ∧
    GoldfarbIdnani.DualQP.multVec G C (insert p A) (GoldfarbIdnani.DualQP.grad a G xbar) =
      GoldfarbIdnani.DualQP.dualStep (GoldfarbIdnani.DualQP.multVec G C (insert p A) (GoldfarbIdnani.DualQP.grad a G x)) r p t ∧
    GoldfarbIdnani.DualQP.slack C b xbar p = GoldfarbIdnani.DualQP.slack C b x p + t * (z ⬝ᵥ GoldfarbIdnani.DualQP.normal C p) :=
  GoldfarbIdnani.DualQP.main a G C b x A p t hG hV
