-- Prove2me | solution 1 for LockingAccInfo.eq8_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:01:22.164243+00:00
-- url     : https://prove2.me/submissions/9a1c1d96-6e05-4a62-9af1-766bbd1bbec9

import Mathlib
import Definitions.hex_b7.hex_8f.Def_QMaxCutSDP_Rounding_Pauli
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
open QMaxCutSDP.Rounding (pauli pauliString)
open QAlgorithms (IsDensityMatrix)
open scoped Matrix

namespace LockingAccInfo.E8

def prodOp {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun x z => ∏ i, A i (x i) (z i)

lemma pauliString_eq {m : ℕ} (y : Fin m → Fin 4) :
    pauliString y = prodOp (fun i => pauli (y i)) := rfl

lemma prodOp_mul {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x w
  simp only [prodOp, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i c => A i (x i) c * B i c (w i))]
  simp [Finset.prod_mul_distrib]

lemma prodOp_trace {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, prodOp]
  rw [Fintype.prod_sum (fun i c => A i c c)]

lemma prodOp_conjTranspose {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext x z
  simp [prodOp, Matrix.conjTranspose_apply, star_prod]
lemma pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_trace_mul (a b : Fin 4) :
    ((pauli a)ᴴ * pauli b).trace = if a = b then 2 else 0 := by
  rw [pauli_herm]
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma prod_ite {m : ℕ} (p : Fin m → Prop) [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then (2 : ℂ) else 0) = if ∀ i, p i then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma herm {m : ℕ} (y : Fin m → Fin 4) : (pauliString y)ᴴ = pauliString y := by
  simp [pauliString_eq, prodOp_conjTranspose, pauli_herm]

lemma trace_mul {m : ℕ} (y y' : Fin m → Fin 4) :
    ((pauliString y)ᴴ * pauliString y').trace = (if y = y' then (2 : ℂ) ^ m else 0) := by
  rw [pauliString_eq, pauliString_eq, prodOp_conjTranspose, prodOp_mul, prodOp_trace]
  simp only [pauli_trace_mul]
  rw [prod_ite]
  simp [funext_iff]


open scoped InnerProductSpace ComplexOrder MatrixOrder

abbrev ι (m : ℕ) := Fin m → Fin 2

noncomputable def flat {m : ℕ} (A : Matrix (ι m) (ι m) ℂ) : EuclideanSpace ℂ (ι m × ι m) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

lemma inner_flat {m : ℕ} (A B : Matrix (ι m) (ι m) ℂ) :
    ⟪flat A, flat B⟫_ℂ = (Aᴴ * B).trace := by
  simp only [flat, PiLp.inner_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [mul_comm]

lemma norm_flat_sq {m : ℕ} (A : Matrix (ι m) (ι m) ℂ) :
    ‖flat A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp [flat, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

lemma entry_bound {m : ℕ} (σ : Matrix (ι m) (ι m) ℂ) (hσ : σ.PosSemidef) (i j : ι m) :
    ‖σ i j‖ ^ 2 ≤ (σ i i).re * (σ j j).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  let c : ι m → EuclideanSpace ℂ (ι m) := fun i => WithLp.toLp 2 (fun k => B k i)
  have hc : ∀ i j, (star B * B) i j = ⟪c i, c j⟫_ℂ := by
    intro i j
    simp [c, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.star_apply, mul_comm]
  have hn : ∀ i, ((star B * B) i i).re = ‖c i‖ ^ 2 := by
    intro i; rw [hc, @norm_sq_eq_re_inner ℂ]; rfl
  rw [hn, hn, hc, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

lemma purity {m : ℕ} (σ : Matrix (ι m) (ι m) ℂ) (hσ : IsDensityMatrix σ) :
    ‖flat σ‖ ^ 2 ≤ 1 := by
  rw [norm_flat_sq]
  have htr : ∑ i, (σ i i).re = 1 := by
    have := congrArg Complex.re hσ.2
    simpa [Matrix.trace, Complex.re_sum] using this
  calc ∑ i, ∑ j, ‖σ i j‖ ^ 2 ≤ ∑ i, ∑ j, (σ i i).re * (σ j j).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry_bound σ hσ.1 i j
    _ = 1 := by rw [← Finset.sum_mul_sum, htr, one_mul]

noncomputable def P {m : ℕ} (y : Fin m → Fin 3) : Matrix (ι m) (ι m) ℂ :=
  pauliString (fun i => (y i).succ)

lemma bessel {m : ℕ} (σ : Matrix (ι m) (ι m) ℂ) :
    ∑ y : Fin m → Fin 3, ‖(P y * σ).trace‖ ^ 2 ≤ 2 ^ m * ‖flat σ‖ ^ 2 := by
  set c : ℝ := (Real.sqrt (2 ^ m))⁻¹ with hcdef
  have hc2 : c ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    rw [hcdef, inv_pow, Real.sq_sqrt (by positivity)]
  let v : (Fin m → Fin 3) → EuclideanSpace ℂ (ι m × ι m) := fun y => (c : ℂ) • flat (P y)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro y y'
    simp only [v, inner_smul_left, inner_smul_right, inner_flat, P, trace_mul]
    have hinj : (fun i => (y i).succ) = (fun i => (y' i).succ) ↔ y = y' := by
      simp [funext_iff]
    simp only [hinj, Complex.conj_ofReal]
    split_ifs
    · rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hc2]; push_cast
      exact inv_mul_cancel₀ (by positivity)
    · simp
  have hb := hv.sum_inner_products_le (x := flat σ) (s := Finset.univ)
  have he : ∀ y, ‖⟪v y, flat σ⟫_ℂ‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ * ‖(P y * σ).trace‖ ^ 2 := by
    intro y
    simp only [v, inner_smul_left, inner_flat, P, herm, Complex.conj_ofReal, norm_mul,
      Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hc2]
  simp only [he, ← Finset.mul_sum] at hb
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [inv_mul_le_iff₀ h2] at hb
  exact hb

end LockingAccInfo.E8

open LockingAccInfo.E8 in
theorem solution (m : ℕ) (σ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (hσ : IsDensityMatrix σ) :
    (1 / (Fintype.card (Fin m → Fin 3) : ℝ)) *
        ∑ y : Fin m → Fin 3, |(pauliString (fun i => (y i).succ) * σ).trace.re| ≤
      (1 / Real.sqrt (Fintype.card (Fin m → Fin 3) : ℝ)) *
        Real.sqrt (∑ y : Fin m → Fin 3, ((pauliString (fun i => (y i).succ) * σ).trace.re) ^ 2) ∧
    (1 / Real.sqrt (Fintype.card (Fin m → Fin 3) : ℝ)) *
        Real.sqrt (∑ y : Fin m → Fin 3, ((pauliString (fun i => (y i).succ) * σ).trace.re) ^ 2) ≤
      (2 / 3 : ℝ) ^ ((m : ℝ) / 2) := by
  set a : (Fin m → Fin 3) → ℝ := fun y => ((pauliString (fun i => (y i).succ) * σ).trace.re)
    with ha
  set N : ℝ := (Fintype.card (Fin m → Fin 3) : ℝ) with hN
  have hN3 : N = 3 ^ m := by simp [hN]
  have hNpos : 0 < N := by rw [hN3]; positivity
  have hS : ∑ y, a y ^ 2 ≤ 2 ^ m := by
    have h1 : ∀ y, a y ^ 2 ≤ ‖(P y * σ).trace‖ ^ 2 := by
      intro y
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    calc ∑ y, a y ^ 2 ≤ ∑ y, ‖(P y * σ).trace‖ ^ 2 := Finset.sum_le_sum fun y _ => h1 y
      _ ≤ 2 ^ m * ‖flat σ‖ ^ 2 := bessel σ
      _ ≤ 2 ^ m * 1 := by gcongr; exact purity σ hσ
      _ = 2 ^ m := mul_one _
  constructor
  · have hcs : ∑ y, |a y| ≤ Real.sqrt N * Real.sqrt (∑ y, a y ^ 2) := by
      have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) (fun y => |a y|)
      simpa [hN, sq_abs] using this
    calc 1 / N * ∑ y, |a y| ≤ 1 / N * (Real.sqrt N * Real.sqrt (∑ y, a y ^ 2)) := by gcongr
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.mul_self_sqrt hNpos.le]
        field_simp
        rfl
  · have key : (2 / 3 : ℝ) ^ ((m : ℝ) / 2) = Real.sqrt (2 ^ m) / Real.sqrt N := by
      rw [hN3, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.div_rpow (by positivity) (by positivity),
        ← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [key, one_div, inv_mul_eq_div]
    gcongr
