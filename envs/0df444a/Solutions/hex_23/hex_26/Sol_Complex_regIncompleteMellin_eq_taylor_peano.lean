-- Prove2me | solution 1 for Complex.regIncompleteMellin_eq_taylor_peano
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:40.933751+00:00
-- url     : https://prove2.me/submissions/2bc6c233-4c9b-4fa7-8887-03a551b73553

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Theorems.hex_ea.hex_66.Thm_Complex_integrableOn_cpow_mul_Icc
public import Theorems.hex_f2.hex_be.Thm_Complex_regIncompleteMellin_pow
public import Theorems.hex_ff.hex_c3.Thm_Complex_eq_taylor_add_mellinPeanoRemainder
public import Theorems.hex_8c.hex_95.Thm_Complex_continuousOn_mellinPeanoRemainder
public import Theorems.hex_12.hex_32.Thm_Complex_regIncompleteMellin_add
public import Theorems.hex_2c.hex_8d.Thm_Complex_regIncompleteMellin_mul_pow
public import Theorems.hex_14.hex_90.Thm_Complex_taylorWithinEval_eq_sum_cpow

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    {K : ℝ → ℂ} (hK : ContDiffOn ℝ N K (Icc 0 a)) {α : ℂ} (hα : 0 < α.re) :
    regIncompleteMellin α a K =
      (∑ k ∈ Finset.range N,
        ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
          ((a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹)) +
      (ascPochhammer ℂ N).eval α *
        regIncompleteMellin (α + N) a (mellinPeanoRemainder N a K) := by
  have hψ : ContinuousOn (mellinPeanoRemainder N a K) (Icc 0 a) :=
    continuousOn_mellinPeanoRemainder hN ha hK
  have hT : ContinuousOn (fun t => taylorWithinEval K (N - 1) (Icc 0 a) 0 t) (Icc 0 a) := by
    simp_rw [taylor_within_apply, sub_zero]
    exact (continuous_finsetSum _ fun k _ => by fun_prop).continuousOn
  have hpowψ : ContinuousOn
      (fun t : ℝ => (t : ℂ) ^ N * mellinPeanoRemainder N a K t) (Icc (0 : ℝ) a) :=
    ((Complex.continuous_ofReal.pow N).continuousOn).mul hψ
  have hsplit : EqOn (fun t : ℝ => K t)
      (fun t : ℝ => taylorWithinEval K (N - 1) (Icc (0 : ℝ) a) 0 t +
        (t : ℂ) ^ N * mellinPeanoRemainder N a K t) (Icc (0 : ℝ) a) := by
    intro t ht
    have halg := eq_taylor_add_mellinPeanoRemainder (K := K) hN ht
    have hsmul : (t ^ N : ℝ) • mellinPeanoRemainder N a K t =
        (t : ℂ) ^ N * mellinPeanoRemainder N a K t := by
      rw [real_smul, ofReal_pow]
    dsimp
    rw [halg, hsmul]
  have hadd := regIncompleteMellin_add hα ha.le hT hpowψ
  have hcongr : regIncompleteMellin α a K =
      regIncompleteMellin α a (fun t =>
        taylorWithinEval K (N - 1) (Icc 0 a) 0 t +
          (t : ℂ) ^ N * mellinPeanoRemainder N a K t) := by
    unfold regIncompleteMellin
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp [mul_add, hsplit ht]
  rw [hcongr, hadd]
  have hTaylor :
      regIncompleteMellin α a (fun t => taylorWithinEval K (N - 1) (Icc 0 a) 0 t) =
        ∑ k ∈ Finset.range N,
          ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
            regIncompleteMellin α a (fun t => (t : ℂ) ^ k) := by
    have hsum : EqOn (fun t => taylorWithinEval K (N - 1) (Icc 0 a) 0 t)
        (fun t => ∑ k ∈ Finset.range N,
          ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) * (t : ℂ) ^ k)
        (Icc 0 a) := by
      intro t _
      simpa [Nat.sub_add_cancel hN] using taylorWithinEval_eq_sum_cpow (n := N - 1) K a t
    unfold regIncompleteMellin
    have hinter :
        (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) *
            taylorWithinEval K (N - 1) (Icc 0 a) 0 t) =
          ∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) *
            ∑ k ∈ Finset.range N,
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                (t : ℂ) ^ k :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by simp [hsum ht]
    rw [hinter]
    have hswap :
        (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) *
            ∑ k ∈ Finset.range N,
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                (t : ℂ) ^ k) =
          ∑ k ∈ Finset.range N,
            ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
              ∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * (t : ℂ) ^ k := by
      have hpoint (t : ℝ) :
          (t : ℂ) ^ (α - 1) *
              ∑ k ∈ Finset.range N,
                ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                  (t : ℂ) ^ k =
            ∑ k ∈ Finset.range N,
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                ((t : ℂ) ^ (α - 1) * (t : ℂ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [hpoint]
      have hterm (k : ℕ) :
          Integrable (fun t : ℝ =>
            ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
              ((t : ℂ) ^ (α - 1) * (t : ℂ) ^ k))
            (volume.restrict (Icc 0 a)) := by
        have hfun :
            (fun t : ℝ =>
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                ((t : ℂ) ^ (α - 1) * (t : ℂ) ^ k)) =
              fun t : ℝ => (t : ℂ) ^ (α - 1) *
                (((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
                  (t : ℂ) ^ k) := by
          funext t; ring
        rw [hfun]
        exact integrableOn_cpow_mul_Icc hα ha.le (by fun_prop)
      rw [integral_finsetSum (Finset.range N) fun k _ => hterm k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_const_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hTaylor]
  have hpow (k : ℕ) :
      regIncompleteMellin α a (fun t => (t : ℂ) ^ k) =
        (a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹ :=
    regIncompleteMellin_pow hα ha k
  simp_rw [hpow]
  have hrem :
      regIncompleteMellin α a (fun t => (t : ℂ) ^ N * mellinPeanoRemainder N a K t) =
        (ascPochhammer ℂ N).eval α *
          regIncompleteMellin (α + N) a (mellinPeanoRemainder N a K) :=
    regIncompleteMellin_mul_pow hα ha hψ N
  rw [hrem]
end Complex
