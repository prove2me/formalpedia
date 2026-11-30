-- Prove2me | solution 1 for Auto.cdw_theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:52:06.537998+00:00
-- url     : https://prove2.me/submissions/1ce1d4ae-c69d-4a7f-9ab5-629eb099b97a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg
public import Theorems.hex_41.hex_af.Thm_Auto_pow4_sum_le_of_capPartition
public import Theorems.hex_70.hex_36.Thm_Auto_clog_succ_le
public import Theorems.hex_50.hex_1b.Thm_Auto_pow4S_nonneg
public import Theorems.hex_56.hex_1b.Thm_Auto_pow4_nonneg


set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ j : Fin N, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f j)) ξ)
      ⊆ capSector (1 / (N : ℝ))
          (capInterval (1 / (N : ℝ)) ((((j : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ))))) :
    nrm4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ cdwConst * (1 + Real.log N) ^ ((1:ℝ) / 4)
          * nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by
  have hN1 : (1:ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hNn : (N : ℝ) ≤ 2 ^ (Nat.clog 2 N) := by
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) N
    exact_mod_cast h
  have hdyadic := pow4_sum_le_of_capPartition hN f hsupp hNn
  -- replace the number of scales by `2 (1 + log N)`
  have hL := clog_succ_le hN
  have hPnn : (0:ℝ) ≤ psiL1 := psiL1_nonneg
  have hs1 : Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))
      ≤ Real.sqrt 14 * Real.sqrt (1 + Real.log N) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 14)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : (1:ℝ) ≤ Real.sqrt (1 + Real.log N) := by
    have h : Real.sqrt 1 ≤ Real.sqrt (1 + Real.log N) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at h
  have hs14 : (0:ℝ) ≤ Real.sqrt 14 := Real.sqrt_nonneg _
  have hKle : 1 + 4 * psiL1 * Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))
      ≤ (1 + 4 * psiL1 * Real.sqrt 14) * Real.sqrt (1 + Real.log N) := by
    nlinarith [hs1, hs2, hs14, hPnn, Real.sqrt_nonneg (1 + Real.log N)]
  have hKnn : (0:ℝ) ≤ 1 + 4 * psiL1 * Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1)) := by
    have := Real.sqrt_nonneg (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))
    nlinarith
  have hsq : Real.sqrt (1 + Real.log N) ^ 2 = 1 + Real.log N :=
    Real.sq_sqrt (by linarith)
  have hKsq : (1 + 4 * psiL1 * Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))) ^ 2
      ≤ (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 * (1 + Real.log N) := by
    have h := pow_le_pow_left₀ hKnn hKle 2
    calc (1 + 4 * psiL1 * Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))) ^ 2
        ≤ ((1 + 4 * psiL1 * Real.sqrt 14) * Real.sqrt (1 + Real.log N)) ^ 2 := h
      _ = (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 * (1 + Real.log N) := by
          rw [mul_pow, hsq]
  -- the resulting bound on the fourth power
  have hTnn : (0:ℝ) ≤ pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun j x ↦ f j x) := pow4S_nonneg _ _
  have hDnn : (0:ℝ) ≤ 1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 * (1 + Real.log N) := by
    positivity
  have hmain : pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ (1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 * (1 + Real.log N))
          * pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by
    refine hdyadic.trans ?_
    have hstep : 1331 * (1 + 4 * psiL1 *
          Real.sqrt (7 * (((Nat.clog 2 N : ℕ) : ℝ) + 1))) ^ 2
        ≤ 1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2 * (1 + Real.log N) := by
      nlinarith [hKsq]
    exact mul_le_mul_of_nonneg_right hstep hTnn
  -- take fourth roots
  have hroot := Real.rpow_le_rpow (pow4_nonneg _ _) hmain (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow hDnn hTnn,
    Real.mul_rpow (by positivity : (0:ℝ) ≤ 1331 * (1 + 4 * psiL1 * Real.sqrt 14) ^ 2)
      (by linarith : (0:ℝ) ≤ 1 + Real.log N)] at hroot
  rw [nrm4, nrmS, cdwConst]
  exact hroot
end Auto
