-- Prove2me | solution 1 for BorderDiffEq.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:55:29.541685+00:00
-- url     : https://prove2.me/submissions/1dc3c4e9-6397-421d-9722-c217f3fea868

import Mathlib
import Definitions.hex_70.hex_1f.Def_BorderDiffEq_shift
import Definitions.hex_12.hex_b8.Def_BorderDiffEq_wronskian
import Definitions.hex_69.hex_21.Def_BorderDiffEq_epsVal
import Definitions.hex_a2.hex_78.Def_BorderDiffEq_epsCoeff

open BorderDiffEq

namespace P2M_24e2cf87

/-- The substitution `y ↦ y + z x`, `x ↦ x` (with `z` the polynomial variable). -/
noncomputable def Ψ (R : Type) [CommRing R] (σ : Type) :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] Polynomial (MvPolynomial (σ ⊕ σ) R) :=
  MvPolynomial.aeval (Sum.elim
    (fun l => Polynomial.C (MvPolynomial.X (Sum.inl l)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr l)))
    (fun l => Polynomial.C (MvPolynomial.X (Sum.inr l))))

lemma shift_eq {R : Type} [CommRing R] {σ : Type} (g : MvPolynomial σ R) :
    shift g = Ψ R σ (MvPolynomial.rename Sum.inl g) := by
  unfold shift Ψ
  rw [MvPolynomial.aeval_rename]
  rfl

lemma Ψ_X_inl {R : Type} [CommRing R] {σ : Type} (l : σ) :
    Ψ R σ (MvPolynomial.X (Sum.inl l)) = Polynomial.C (MvPolynomial.X (Sum.inl l)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr l)) := by
  simp [Ψ]

lemma Ψ_X_inr {R : Type} [CommRing R] {σ : Type} (l : σ) :
    Ψ R σ (MvPolynomial.X (Sum.inr l)) = Polynomial.C (MvPolynomial.X (Sum.inr l)) := by
  simp [Ψ]

lemma Ψ_C {R : Type} [CommRing R] {σ : Type} (c : R) :
    Ψ R σ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [Ψ]

lemma eval_Ψ {R : Type} [CommRing R] {σ : Type} (a : MvPolynomial (σ ⊕ σ) R) :
    (Ψ R σ a).eval 0 = a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    rcases v with l | l
    · simp [Ψ_X_inl]
    · simp [Ψ_X_inr]

lemma deriv_Ψ {R : Type} [CommRing R] {σ : Type} (a : MvPolynomial (σ ⊕ σ) R) :
    ∃ b, Polynomial.derivative (Ψ R σ a) = Ψ R σ b := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨bp, hbp⟩ := hp
    obtain ⟨bq, hbq⟩ := hq
    exact ⟨bp + bq, by rw [map_add, Polynomial.derivative_add, hbp, hbq, map_add]⟩
  | mul_X p v hp =>
    obtain ⟨bp, hbp⟩ := hp
    have hv : ∃ e, Polynomial.derivative (Ψ R σ (MvPolynomial.X v)) = Ψ R σ e := by
      rcases v with l | l
      · exact ⟨MvPolynomial.X (Sum.inr l), by simp [Ψ_X_inl, Ψ_X_inr]⟩
      · exact ⟨0, by simp [Ψ_X_inr]⟩
    obtain ⟨e, he⟩ := hv
    refine ⟨bp * MvPolynomial.X v + p * e, ?_⟩
    rw [map_mul, Polynomial.derivative_mul, hbp, he, map_add, map_mul, map_mul]

lemma iter_deriv_Ψ {R : Type} [CommRing R] {σ : Type} (j : ℕ) :
    ∀ a : MvPolynomial (σ ⊕ σ) R, ∃ b, Polynomial.derivative^[j] (Ψ R σ a) = Ψ R σ b := by
  induction j with
  | zero => intro a; exact ⟨a, rfl⟩
  | succ j ih =>
    intro a
    obtain ⟨b1, hb1⟩ := deriv_Ψ a
    obtain ⟨b2, hb2⟩ := ih b1
    exact ⟨b2, by rw [Function.iterate_succ_apply, hb1, hb2]⟩

lemma wronskian_shift_eq {R : Type} [CommRing R] {σ : Type} {r : ℕ}
    (T : Fin r → MvPolynomial σ R) :
    ∃ w, wronskian (fun i => shift (T i)) = Ψ R σ w := by
  choose b hb using fun (i : Fin r) (j : Fin r) =>
    iter_deriv_Ψ (R := R) (σ := σ) (j : ℕ) (MvPolynomial.rename Sum.inl (T i))
  refine ⟨(Matrix.of b).det, ?_⟩
  unfold wronskian
  rw [AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [shift_eq, hb]

section Eps

variable {F : Type} [Field F]

lemma epsCoeff_coeff {ι : Type} (m : ℤ) (P : Polynomial (MvPolynomial ι (LaurentSeries F)))
    (i : ℕ) (μ : ι →₀ ℕ) :
    ((epsCoeff m P).coeff i).coeff μ = ((P.coeff i).coeff μ).coeff m := by
  classical
  unfold epsCoeff
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hi
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hμ
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; simp
  · rw [Polynomial.notMem_support_iff.mp hi]; simp

lemma epsCoeff_add {ι : Type} (m : ℤ) (P Q : Polynomial (MvPolynomial ι (LaurentSeries F))) :
    epsCoeff m (P + Q) = epsCoeff m P + epsCoeff m Q := by
  ext i μ
  simp only [epsCoeff_coeff, Polynomial.coeff_add, MvPolynomial.coeff_add, HahnSeries.coeff_add]

lemma epsCoeff_zero {ι : Type} (m : ℤ) :
    epsCoeff m (0 : Polynomial (MvPolynomial ι (LaurentSeries F))) = 0 := by
  ext i μ
  simp [epsCoeff_coeff]

noncomputable def epsHom {ι : Type} (m : ℤ) :
    Polynomial (MvPolynomial ι (LaurentSeries F)) →+ Polynomial (MvPolynomial ι F) where
  toFun := epsCoeff m
  map_zero' := epsCoeff_zero m
  map_add' := epsCoeff_add m

lemma epsCoeff_smul_map {ι : Type} (m : ℤ) (c : LaurentSeries F)
    (Q : Polynomial (MvPolynomial ι F)) :
    epsCoeff m (c • Polynomial.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)) Q) =
      c.coeff m • Q := by
  ext i μ
  rw [epsCoeff_coeff]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_map, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_map, smul_eq_mul]
  rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

lemma Ψ_map {σ : Type} (a : MvPolynomial (σ ⊕ σ) F) :
    Ψ (LaurentSeries F) σ (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) a) =
      Polynomial.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)) (Ψ F σ a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp, MvPolynomial.map_X]
    congr 1
    rcases v with l | l
    · simp [Ψ_X_inl]
    · simp [Ψ_X_inr]

lemma epsCoeff_Ψ_eq_zero {σ : Type} (m : ℤ) (w : MvPolynomial (σ ⊕ σ) (LaurentSeries F))
    (hw : ∀ μ, (w.coeff μ).coeff m = 0) : epsCoeff m (Ψ (LaurentSeries F) σ w) = 0 := by
  have h1 : Ψ (LaurentSeries F) σ w = ∑ μ ∈ w.support, (w.coeff μ) •
      Polynomial.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F))
        (Ψ F σ (MvPolynomial.monomial μ 1)) := by
    conv_lhs => rw [MvPolynomial.as_sum w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Ψ_map, MvPolynomial.map_monomial, map_one, ← map_smul, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  have h2 : epsCoeff m (Ψ (LaurentSeries F) σ w) = epsHom m (Ψ (LaurentSeries F) σ w) := rfl
  rw [h2, h1, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  show epsCoeff m _ = 0
  rw [epsCoeff_smul_map, hw μ, zero_smul]

lemma epsCoeff_ne_zero {ι : Type} (m : ℤ) (P : Polynomial (MvPolynomial ι (LaurentSeries F)))
    (hP : P ≠ 0) (hm : epsVal P = m) : epsCoeff m P ≠ 0 := by
  unfold epsVal at hm
  obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_inf P.support
    (Polynomial.nonempty_support_iff.mpr hP)
    (fun i => (P.coeff i).support.inf fun μ => ((P.coeff i).coeff μ).orderTop)
  have hci : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hne : (P.coeff i).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hci (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨μ, hμ, hμ_eq⟩ := Finset.exists_mem_eq_inf (P.coeff i).support hne
    (fun μ => ((P.coeff i).coeff μ).orderTop)
  rw [hi_eq] at hm
  rw [hμ_eq] at hm
  have hc := HahnSeries.coeff_orderTop_ne hm
  intro h0
  apply hc
  rw [← epsCoeff_coeff, h0]
  simp

end Eps

end P2M_24e2cf87

theorem solution (F : Type) [Field F] [CharZero F] (n r : ℕ)
    (T : Fin r → MvPolynomial (Fin n) (LaurentSeries F))
    (hW : wronskian (fun i => shift (T i)) ≠ 0) (m : ℤ)
    (hm : epsVal (wronskian (fun i => shift (T i))) = m) :
    (epsCoeff m (wronskian (fun i => shift (T i)))).eval 0 ≠ 0 := by
  obtain ⟨w, hw⟩ := P2M_24e2cf87.wronskian_shift_eq T
  intro h0
  have hw0 : ∀ μ, (w.coeff μ).coeff m = 0 := by
    intro μ
    have h1 := congrArg (MvPolynomial.coeff μ) h0
    rw [← Polynomial.coeff_zero_eq_eval_zero, P2M_24e2cf87.epsCoeff_coeff, hw,
      Polynomial.coeff_zero_eq_eval_zero, P2M_24e2cf87.eval_Ψ] at h1
    simpa using h1
  have hE : epsCoeff m (wronskian (fun i => shift (T i))) = 0 := by
    rw [hw]
    exact P2M_24e2cf87.epsCoeff_Ψ_eq_zero m w hw0
  exact P2M_24e2cf87.epsCoeff_ne_zero m _ hW hm hE
