-- Prove2me | solution 1 for LogNegMonotone.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:57:15.369913+00:00
-- url     : https://prove2.me/submissions/d23a4971-00ae-4451-b862-8404cb0d1ca8

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section
namespace LogNegMonotone
open QAlgorithms

lemma cfc_cont {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  exact (Matrix.finite_real_spectrum (A := H)).continuousOn f

lemma sq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Hᴴ * H = cfc (fun x : ℝ => |x|^2) H := by
  rw [hH.eq]
  have h1 : cfc (fun x : ℝ => x * x) H = cfc (fun x : ℝ => x) H * cfc (fun x : ℝ => x) H :=
    cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) H (cfc_cont _ _) (cfc_cont _ _)
  rw [cfc_id' ℝ H] at h1
  rw [← h1]
  exact (cfc_congr (fun x _ => by simp [sq_abs, sq])).symm

lemma traceNorm_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    traceNorm H = (cfc (fun x : ℝ => max x 0) H).trace.re
      + (cfc (fun x : ℝ => max (-x) 0) H).trace.re := by
  unfold traceNorm
  rw [sq_cfc hH]
  have h2 : cfc Real.sqrt (cfc (fun x : ℝ => |x|^2) H) = cfc (fun x : ℝ => |x|) H := by
    rw [← cfc_comp Real.sqrt (fun x : ℝ => |x|^2) H hH.isSelfAdjoint
      ((Matrix.finite_real_spectrum (A := H)).image _ |>.continuousOn _) (cfc_cont _ _)]
    exact cfc_congr (fun x _ => by simp [Function.comp, Real.sqrt_sq_eq_abs])
  rw [h2]
  have h3 : cfc (fun x : ℝ => |x|) H = cfc (fun x : ℝ => max x 0) H + cfc (fun x : ℝ => max (-x) 0) H := by
    rw [← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
    refine cfc_congr (fun x _ => ?_)
    rcases le_total 0 x with h | h
    · simp [abs_of_nonneg h, h]
    · simp [abs_of_nonpos h, h]
  rw [h3, Matrix.trace_add]; simp



lemma trace_mul_psd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have : (star C * C * Q).trace = (C * Q * Cᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]; simp [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [this]
  have h := (hQ.mul_mul_conjTranspose_same C).trace_nonneg
  exact (Complex.nonneg_iff.1 h).1

lemma cfc_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (cfc f H).PosSemidef := by
  have : 0 ≤ cfc f H := cfc_nonneg (fun x _ => hf x)
  exact Matrix.nonneg_iff_posSemidef.1 this

lemma traceNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    traceNorm (P - Q) ≤ P.trace.re + Q.trace.re := by
  have hH : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  set H := P - Q with hHdef
  rw [traceNorm_herm hH]
  set E1 := cfc (fun x : ℝ => if 0 < x then (1:ℝ) else 0) H with hE1
  set E1' := cfc (fun x : ℝ => if 0 < x then (0:ℝ) else 1) H with hE1'
  set E2 := cfc (fun x : ℝ => if x < 0 then (1:ℝ) else 0) H with hE2
  set E2' := cfc (fun x : ℝ => if x < 0 then (0:ℝ) else 1) H with hE2'
  have s1 : E1 + E1' = 1 := by
    rw [hE1, hE1', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h])
  have s2 : E2 + E2' = 1 := by
    rw [hE2, hE2', ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _), ← cfc_one ℝ H]
    exact cfc_congr (fun x _ => by by_cases h : x < 0 <;> simp [h])
  have p1 : E1.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p1' : E1'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : 0 < x <;> simp [h])
  have p2 : E2.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have p2' : E2'.PosSemidef := cfc_psd H _ (fun x => by by_cases h : x < 0 <;> simp [h])
  have hp : cfc (fun x : ℝ => max x 0) H = E1 * H := by
    have : cfc (fun x : ℝ => (if 0 < x then (1:ℝ) else 0) * x) H = E1 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if 0 < x then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    rw [← this]
    exact cfc_congr (fun x _ => by by_cases h : 0 < x <;> simp [h, le_of_lt, not_lt.1])
  have hm : cfc (fun x : ℝ => max (-x) 0) H = -(E2 * H) := by
    have : cfc (fun x : ℝ => (if x < 0 then (1:ℝ) else 0) * x) H = E2 * cfc (fun x : ℝ => x) H :=
      cfc_mul (a := H) (fun x : ℝ => if x < 0 then (1:ℝ) else 0) (fun x : ℝ => x) (cfc_cont _ _) (cfc_cont _ _)
    rw [cfc_id' ℝ H] at this
    have h2 : cfc (fun x : ℝ => -((if x < 0 then (1:ℝ) else 0) * x)) H = -(E2 * H) := by
      rw [cfc_neg (a := H), this]
    rw [← h2]
    exact cfc_congr (fun x _ => by
      by_cases h : x < 0
      · simp [h, le_of_lt]
      · simp [h]; exact not_lt.1 h)
  rw [hp, hm]
  have a1 := trace_mul_psd_nonneg p1 hP
  have a2 := trace_mul_psd_nonneg p1 hQ
  have a3 := trace_mul_psd_nonneg p1' hP
  have a4 := trace_mul_psd_nonneg p2 hP
  have a5 := trace_mul_psd_nonneg p2 hQ
  have a6 := trace_mul_psd_nonneg p2' hQ
  have t1 : (E1 * P).trace.re + (E1' * P).trace.re = P.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, s1, Matrix.one_mul]
  have t2 : (E2 * Q).trace.re + (E2' * Q).trace.re = Q.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, s2, Matrix.one_mul]
  have e1 : (E1 * H).trace.re = (E1 * P).trace.re - (E1 * Q).trace.re := by
    rw [hHdef, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have e2 : (-(E2 * H)).trace.re = (E2 * Q).trace.re - (E2 * P).trace.re := by
    rw [hHdef, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub, Complex.neg_re, Complex.sub_re]; ring
  rw [e1, e2]
  linarith



lemma matAbs_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    matAbs H = cfc (fun x : ℝ => max x 0) H + cfc (fun x : ℝ => max (-x) 0) H := by
  unfold matAbs
  rw [sq_cfc hH]
  have h2 : cfc Real.sqrt (cfc (fun x : ℝ => |x|^2) H) = cfc (fun x : ℝ => |x|) H := by
    rw [← cfc_comp Real.sqrt (fun x : ℝ => |x|^2) H hH.isSelfAdjoint
      ((Matrix.finite_real_spectrum (A := H)).image _ |>.continuousOn _) (cfc_cont _ _)]
    exact cfc_congr (fun x _ => by simp [Function.comp, Real.sqrt_sq_eq_abs])
  rw [h2, ← cfc_add (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
  refine cfc_congr (fun x _ => ?_)
  rcases le_total 0 x with h | h
  · simp [abs_of_nonneg h, h]
  · simp [abs_of_nonpos h, h]

lemma herm_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    H = cfc (fun x : ℝ => max x 0) H - cfc (fun x : ℝ => max (-x) 0) H := by
  rw [← cfc_sub (a := H) _ _ (cfc_cont _ _) (cfc_cont _ _)]
  conv_lhs => rw [← cfc_id' ℝ H]
  exact cfc_congr (fun x _ => by
    rcases le_total 0 x with h | h
    · simp [h]
    · simp [h])

theorem eq_7_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΨ : IsPositiveMap Ψ)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm (Ψ X) ≤ (Ψ (matAbs X)).trace.re := by
  have hp := cfc_psd X (fun x : ℝ => max x 0) (fun x => le_max_right _ _)
  have hm := cfc_psd X (fun x : ℝ => max (-x) 0) (fun x => le_max_right _ _)
  have h1 : Ψ X = Ψ (cfc (fun x : ℝ => max x 0) X) - Ψ (cfc (fun x : ℝ => max (-x) 0) X) := by
    rw [← map_sub, ← herm_decomp hX]
  rw [h1, matAbs_herm hX, map_add, Matrix.trace_add, Complex.add_re]
  exact traceNorm_sub_le (hΨ _ hp) (hΨ _ hm)

end LogNegMonotone

open LogNegMonotone QAlgorithms in
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΨ : IsPositiveMap Ψ)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm (Ψ X) ≤ (Ψ (matAbs X)).trace.re := eq_7_aux Ψ hΨ X hX
