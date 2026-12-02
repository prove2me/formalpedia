-- Prove2me | solution 1 for SubsysAQEC.Sufficient.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:10.130801+00:00
-- url     : https://prove2.me/submissions/2ae936bf-1c6e-4d21-bc96-683def001fbc

import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder


private theorem broad_trace_sqrt_rank1 {n : Type} [Fintype n] [DecidableEq n]
    (v : n → ℂ) :
    (Matrix.trace (CFC.sqrt (vecMulVec v (star v)))).re = Real.sqrt (star v ⬝ᵥ v).re := by
  let t : ℝ := (star v ⬝ᵥ v).re
  let P : Matrix n n ℂ := vecMulVec v (star v)
  have hvnonneg : 0 ≤ star v ⬝ᵥ v := dotProduct_star_self_nonneg v
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hvnonneg).1
  have hvreal : star v ⬝ᵥ v = (t : ℂ) := Complex.eq_re_of_ofReal_le hvnonneg
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
  have hPP : P * P = (t : ℂ) • P := by
    simp only [P, vecMulVec_mul_vecMulVec, hvreal, vecMulVec_smul]
  have htr : P.trace = (t : ℂ) := by
    simpa [P, trace_vecMulVec, dotProduct_comm] using hvreal
  by_cases ht0 : t = 0
  · have hv0 : v = 0 := dotProduct_star_self_eq_zero.mp (by simpa [ht0] using hvreal)
    simp [hv0]
  · have hts : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne ht (Ne.symm ht0)))
    let c : ℂ := ((Real.sqrt t)⁻¹ : ℝ)
    have hc : 0 ≤ c := Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg t))
    have hscalar : c * c * (t : ℂ) = 1 := by
      simp only [c, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
      field_simp
      exact (Real.sq_sqrt ht).symm
    have hAA : (c • P) * (c • P) = P := by
      rw [smul_mul_smul_comm, hPP, smul_smul, hscalar, one_smul]
    have hsqrt : CFC.sqrt P = c • P := CFC.sqrt_unique hAA (hP.smul hc).nonneg
    change (CFC.sqrt P).trace.re = Real.sqrt t
    rw [hsqrt, trace_smul, htr]
    simp only [c, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
    exact (Real.sq_sqrt ht).symm


open WildeQIT in
 theorem solution {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) :
    rootFidelity (vecMulVec ψ (star ψ)) σ =
      Real.sqrt (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
  let P : Matrix n n ℂ := vecMulVec ψ (star ψ)
  let S : Matrix n n ℂ := CFC.sqrt σ
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star ψ
  have hPP : P * P = P := by
    simp only [P, vecMulVec_mul_vecMulVec, hψ, one_smul]
  have hPsqrt : CFC.sqrt P = P := CFC.sqrt_unique hPP hP.nonneg
  have hS : S.PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hGram : (P * S)ᴴ * (P * S) = vecMulVec (S *ᵥ ψ) (star (S *ᵥ ψ)) := by
    calc
      _ = S * (P * P) * S := by
        simp only [conjTranspose_mul, hS.isHermitian.eq, hP.isHermitian.eq, Matrix.mul_assoc]
      _ = S * P * S := by rw [hPP]
      _ = vecMulVec (S *ᵥ ψ) (star (S *ᵥ ψ)) := by
        simp only [P, mul_vecMulVec, vecMulVec_mul, star_mulVec, hS.isHermitian.eq]
  have hinner : star (S *ᵥ ψ) ⬝ᵥ (S *ᵥ ψ) = star ψ ⬝ᵥ (σ *ᵥ ψ) := by
    rw [star_mulVec, hS.isHermitian.eq, ← dotProduct_mulVec, mulVec_mulVec, hSS]
  change (Matrix.trace (CFC.sqrt ((CFC.sqrt P * S)ᴴ * (CFC.sqrt P * S)))).re = _
  rw [hPsqrt, hGram, broad_trace_sqrt_rank1, hinner]

