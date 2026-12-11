-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_183
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:46:55.872328+00:00
-- url     : https://prove2.me/submissions/2d65a85b-c403-47dc-9b2c-ad60063db132

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_2d.hex_95.Def_FuchsThesis_Holevo_mutualInfo
import Definitions.hex_b1.hex_78.Def_FuchsThesis_Holevo_eigval
import Definitions.hex_45.hex_83.Def_FuchsThesis_Holevo_eigCoord
import Definitions.hex_e4.hex_43.Def_FuchsThesis_Holevo_lyapInv
import Theorems.hex_fa.hex_61.Thm_FuchsThesis_Holevo_eq_3_156
import Theorems.hex_64.hex_2d.Thm_FuchsThesis_Holevo_eq_3_181


open Matrix
open scoped MatrixOrder ComplexOrder

private lemma fisher_trace_nonneg {d : Type} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (A * X).trace.re := by
  let S := CFC.sqrt X
  have hS := (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self _ hX.nonneg
  have hsand : (S * A * S).PosSemidef := by
    simpa only [S, hS.eq] using hA.conjTranspose_mul_mul_same S
  have ht : (S * A * S).trace = (A * X).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm S, Matrix.mul_assoc, hSS]
  exact (Complex.nonneg_iff.mp (ht ▸ hsand.trace_nonneg)).1

private lemma fisher_term_bound {d : Type} [Fintype d] [DecidableEq d]
    (ρ L Δ X : Matrix d d ℂ) (hρ : ρ.PosSemidef) (hL : L.IsHermitian) (hX : X.PosSemidef)
    (hlyap : (1 / 2 : ℂ) • (ρ * L + L * ρ) = Δ) :
    (Δ * X).trace.re ^ 2 / (ρ * X).trace.re ≤ (L * ρ * L * X).trace.re := by
  let p := (ρ * X).trace.re
  let a := (Δ * X).trace.re
  let c := a / p
  let K := L - (c : ℂ) • (1 : Matrix d d ℂ)
  have hK : K.IsHermitian := hL.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hKρ : (K * ρ * K).PosSemidef := by
    simpa only [hK.eq] using hρ.conjTranspose_mul_mul_same K
  have hLρ : (L * ρ * L).PosSemidef := by
    simpa only [hL.eq] using hρ.conjTranspose_mul_mul_same L
  have htwo : L * ρ + ρ * L = (2 : ℂ) • Δ := by
    rw [← hlyap, smul_smul, add_comm]
    norm_num
  have hpoly : K * ρ * K = L * ρ * L - (c : ℂ) • (L * ρ + ρ * L) +
      ((c : ℂ) * (c : ℂ)) • ρ := by
    simp only [K, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_add, smul_smul]
    abel
  have hquad := fisher_trace_nonneg hKρ hX
  rw [hpoly, htwo] at hquad
  simp only [add_mul, sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero] at hquad
  change a ^ 2 / p ≤ _
  by_cases hp : p = 0
  · simpa [hp] using fisher_trace_nonneg hLρ hX
  · change 0 ≤ (L * ρ * L * X).trace.re - c * (2 * a) + c * c * p at hquad
    have hca : c * p = a := div_mul_cancel₀ _ hp
    have hcq : c * c * p = c * a := by rw [mul_assoc, hca]
    have hc2 : a ^ 2 / p = c * a := by dsimp [c]; ring
    rw [hcq] at hquad
    rw [hc2]
    linarith

private lemma fisher_trace_eq {d : Type} [Fintype d] [DecidableEq d]
    (ρ L Δ : Matrix d d ℂ) (hlyap : (1 / 2 : ℂ) • (ρ * L + L * ρ) = Δ) :
    (L * ρ * L).trace = (Δ * L).trace := by
  rw [← hlyap, Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_cycle ρ L L, smul_eq_mul]
  ring


open Matrix FuchsThesis.Holevo
open scoped ComplexOrder MatrixOrder

private theorem lyap_trace_spectral {d : Type} [Fintype d] [DecidableEq d]
    (ρ Δ : Matrix d d ℂ) (hρ : ρ.IsHermitian) (hΔ : Δ.IsHermitian) :
    (Δ * lyapInv ρ Δ).trace =
      ((∑ j, ∑ k, if eigval ρ j + eigval ρ k ≠ 0 then
        2 / (eigval ρ j + eigval ρ k) * ‖eigCoord ρ Δ j k‖ ^ 2 else 0 : ℝ) : ℂ) := by
  classical
  let U : Matrix d d ℂ := hρ.eigenvectorUnitary
  let C := eigCoord ρ Δ
  let S : Matrix d d ℂ := Matrix.of fun j k => if eigval ρ j + eigval ρ k ≠ 0 then
      ((2 / (eigval ρ j + eigval ρ k) : ℝ) : ℂ) * C j k else 0
  have hC : C = star U * Δ * U := by simp [C, eigCoord, hρ, U]
  have hCh : C.IsHermitian := hC ▸ isHermitian_conjTranspose_mul_mul U hΔ
  have hS : lyapInv ρ Δ = U * S * star U := by simp [lyapInv, hρ, U, S, C]
  have htr : (Δ * lyapInv ρ Δ).trace = (S * C).trace := by
    rw [hS, ← Matrix.mul_assoc, trace_mul_comm _ (star U), hC]
    rw [← trace_mul_comm (star U * Δ * U) S]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  change S j k * C k j = _
  have he : C k j = star (C j k) := (congrFun (congrFun hCh.eq k) j).symm
  by_cases h : eigval ρ j + eigval ρ k ≠ 0
  · simp only [S, Matrix.of_apply, if_pos h, he, Complex.ofReal_mul]
    rw [mul_assoc]
    congr 1
    change C j k * (starRingEnd ℂ) (C j k) = ((‖C j k‖ ^ 2 : ℝ) : ℂ)
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  · simp [S, h]

open Matrix FuchsThesis.Holevo FuchsVdGraaf
open scoped MatrixOrder ComplexOrder

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1)
    {m : ℕ} (E : Fin m → Matrix d d ℂ) (hE : FuchsVdGraaf.IsPOVM E) (t : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    -(Matrix.trace (lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0) * mixState ρ0 ρ1 t *
          lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0))).re ≤
        deriv (deriv (fun s => mutualInfo ρ0 ρ1 E s)) t ∧
      Matrix.trace (lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0) * mixState ρ0 ρ1 t *
          lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0)) =
        Matrix.trace ((ρ1 - ρ0) * lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0)) ∧
      Matrix.trace ((ρ1 - ρ0) * lyapInv (mixState ρ0 ρ1 t) (ρ1 - ρ0)) =
        ((∑ j, ∑ k,
          if eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k ≠ 0 then
            2 / (eigval (mixState ρ0 ρ1 t) j + eigval (mixState ρ0 ρ1 t) k) *
              ‖eigCoord (mixState ρ0 ρ1 t) (ρ1 - ρ0) j k‖ ^ 2
          else 0 : ℝ) : ℂ) := by
  classical
  let ρ := mixState ρ0 ρ1 t
  let Δ := ρ1 - ρ0
  let L := lyapInv ρ Δ
  have hρ : ρ.PosSemidef := by
    change ((1 - t) • ρ0 + t • ρ1).PosSemidef
    exact (add_nonneg (smul_nonneg (sub_nonneg.mpr ht.2.le) h0.1.nonneg)
      (smul_nonneg ht.1.le h1.1.nonneg)).posSemidef
  have hΔ : Δ.IsHermitian := h1.1.isHermitian.sub h0.1.isHermitian
  obtain ⟨_, hL, hlyap⟩ := FuchsThesis.Holevo.eq_3_181 ρ0 ρ1 h0 h1 t ht
  refine ⟨?_, fisher_trace_eq ρ L Δ hlyap, lyap_trace_spectral ρ Δ hρ.isHermitian hΔ⟩
  rw [(FuchsThesis.Holevo.eq_3_156 ρ0 ρ1 h0 h1 E hE t ht).2.deriv, neg_le_neg_iff]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    fisher_term_bound ρ L Δ (E b) hρ hL (hE.1 b) hlyap)
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hE.2, mul_one] at hsum
  exact hsum
