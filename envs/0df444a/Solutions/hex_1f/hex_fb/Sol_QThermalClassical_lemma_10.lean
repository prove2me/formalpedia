-- Prove2me | solution 1 for QThermalClassical.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:42:09.292132+00:00
-- url     : https://prove2.me/submissions/88a7ffe2-2ea1-4570-ae46-b689f6b7a902

import Mathlib
import Definitions.hex_7a.hex_98.Def_QThermalClassical_IsHermitianMonomial

set_option autoImplicit false

namespace QT10
open QThermalClassical

lemma phase_mul {a b : ℂ} (ha : IsPhase a) (hb : IsPhase b) : IsPhase (a * b) := by
  unfold IsPhase at *
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [Complex.I_mul_I]

lemma phase_star {a : ℂ} (ha : IsPhase a) : IsPhase (star a) := by
  unfold IsPhase at *
  rcases ha with rfl | rfl | rfl | rfl <;> simp [Complex.star_def, Complex.conj_I]

lemma phase_one : IsPhase 1 := Or.inl rfl

lemma pauli1_mul (a b : Fin 4) : ∃ (c : ℂ) (m : Fin 4), IsPhase c ∧ pauli1 a * pauli1 b = c • pauli1 m := by
  fin_cases a <;> fin_cases b
  · exact ⟨1, 0, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨1, 1, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨1, 2, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨1, 3, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨1, 1, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨1, 0, phase_one, by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, Matrix.mul_apply, Fintype.sum_bool]⟩
  · exact ⟨Complex.I, 3, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨-Complex.I, 2, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨1, 2, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨-Complex.I, 3, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨1, 0, phase_one, by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliY, Matrix.mul_apply, Fintype.sum_bool]⟩
  · exact ⟨Complex.I, 1, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨1, 3, phase_one, by ext i j; cases i <;> cases j <;> simp [pauli1]⟩
  · exact ⟨Complex.I, 2, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨-Complex.I, 1, by simp [IsPhase], by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
        Fintype.sum_bool]⟩
  · exact ⟨1, 0, phase_one, by ext i j; cases i <;> cases j <;>
      simp [pauli1, QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool]⟩

lemma pauli1_herm (a : Fin 4) : (pauli1 a).conjTranspose = pauli1 a := by
  fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I]

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]

lemma tensorOp_ct (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).conjTranspose = tensorOp (fun q => (M q).conjTranspose) := by
  ext a b
  simp [tensorOp, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P).conjTranspose = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_ct]
  simp only [pauli1_herm]

lemma one_eq : (1 : Op Q) = pauliOp (fun _ => 0) := by
  ext a b
  simp only [pauliOp, tensorOp, pauli1, Matrix.of_apply, if_true, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

def PP (E : Op Q) : Prop := ∃ (c : ℂ) (P : PauliWord Q), IsPhase c ∧ E = c • pauliOp P

lemma pauliOp_mul (P R : PauliWord Q) : PP (pauliOp P * pauliOp R) := by
  choose c m hc hm using pauli1_mul
  refine ⟨∏ q, c (P q) (R q), fun q => m (P q) (R q), ?_, ?_⟩
  · exact Finset.prod_induction _ IsPhase (fun _ _ => phase_mul) phase_one (fun q _ => hc _ _)
  · unfold pauliOp
    rw [tensorOp_mul, ← tensorOp_smul]
    simp only [hm]

lemma PP_mul {A B : Op Q} (hA : PP A) (hB : PP B) : PP (A * B) := by
  obtain ⟨a, P, ha, rfl⟩ := hA
  obtain ⟨b, R, hb, rfl⟩ := hB
  obtain ⟨c, S, hc, hS⟩ := pauliOp_mul P R
  refine ⟨a * b * c, S, phase_mul (phase_mul ha hb) hc, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, hS, smul_smul, smul_smul]

lemma PP_ct {A : Op Q} (hA : PP A) : PP A.conjTranspose := by
  obtain ⟨a, P, ha, rfl⟩ := hA
  exact ⟨star a, P, phase_star ha, by rw [Matrix.conjTranspose_smul, pauliOp_herm]⟩

lemma PP_one : PP (1 : Op Q) := ⟨1, fun _ => 0, phase_one, by rw [one_smul, one_eq]⟩

lemma listProd_PP (L : List (PauliWord Q)) : PP (listProd L) := by
  induction L with
  | nil => simpa [listProd] using (PP_one (Q := Q))
  | cons x L ih =>
    have : listProd (x :: L) = pauliOp x * listProd L := by simp [listProd]
    rw [this]
    exact PP_mul ⟨1, x, phase_one, (one_smul _ _).symm⟩ ih

lemma pauliProd_PP {C : List (PauliWord Q)} {E : Op Q} (h : IsPauliProd C E) : PP E := by
  obtain ⟨ω, L, hω, _, rfl⟩ := h
  obtain ⟨c, P, hc, hP⟩ := listProd_PP L
  exact ⟨ω * c, P, phase_mul hω hc, by rw [hP, smul_smul]⟩

def Good (X : Op Q) : Prop :=
  ∃ (r : ℂ) (P : PauliWord Q), (r = 0 ∨ r = 1 ∨ r = -1) ∧ X = r • pauliOp P

lemma coef {r k : ℂ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (hk : IsPhase k) :
    let z := (1 / 2 : ℂ) * (r * k + star (r * k))
    z = 0 ∨ z = 1 ∨ z = -1 := by
  unfold IsPhase at hk
  rcases hr with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp [Complex.star_def, Complex.conj_I] <;> norm_num

lemma good_step {X E₁ E₂ : Op Q} (hX : Good X) (h1 : PP E₁) (h2 : PP E₂) :
    Good ((1 / 2 : ℂ) • (E₁ * X * E₂.conjTranspose + E₂ * X * E₁.conjTranspose)) := by
  obtain ⟨r, P, hr, rfl⟩ := hX
  have hreal : star r = r := by
    rcases hr with rfl | rfl | rfl <;> simp
  obtain ⟨k, R, hk, hR⟩ := PP_mul (PP_mul h1 ⟨1, P, phase_one, (one_smul _ _).symm⟩) (PP_ct h2)
  have hA : E₁ * (r • pauliOp P) * E₂.conjTranspose = (r * k) • pauliOp R := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hR, smul_smul]
  have hB : E₂ * (r • pauliOp P) * E₁.conjTranspose
      = (E₁ * (r • pauliOp P) * E₂.conjTranspose).conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauliOp_herm, hreal, Matrix.mul_assoc]
  refine ⟨(1 / 2 : ℂ) * (r * k + star (r * k)), R, coef hr hk, ?_⟩
  rw [hB, hA, Matrix.conjTranspose_smul, pauliOp_herm, ← add_smul, smul_smul]

lemma good_of {X : Op Q} {C : List (PauliWord Q)} (hX : IsHermitianMonomial X C) : Good X := by
  induction hX with
  | base => exact ⟨1, fun _ => 0, Or.inr (Or.inl rfl), by rw [one_smul, one_eq]⟩
  | step _ h1 h2 ih => exact good_step ih (pauliProd_PP h1) (pauliProd_PP h2)

end QT10

open QThermalClassical in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (X : Op Q) (C : List (PauliWord Q))
    (hX : IsHermitianMonomial X C) :
    X = 0 ∨ ∃ P : PauliWord Q, X = pauliOp P ∨ X = -pauliOp P := by
  obtain ⟨r, P, hr, rfl⟩ := QT10.good_of hX
  rcases hr with rfl | rfl | rfl
  · left; rw [zero_smul]
  · right; exact ⟨P, Or.inl (one_smul _ _)⟩
  · right; exact ⟨P, Or.inr (by rw [neg_smul, one_smul])⟩

#print axioms solution
