-- Prove2me | solution 1 for TransducerLCU.reuseExtrapolationError
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T20:04:58.934159+00:00
-- url     : https://prove2.me/submissions/755ab460-0cf2-437f-b9e2-9f4badd23fbe

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse
import Theorems.hex_f2.hex_ba.Thm_TransducerLCU_lemma_2_7
import Theorems.hex_71.hex_67.Thm_TransducerLCU_reuseShiftedWindow
import Theorems.hex_13.hex_ea.Thm_TransducerLCU_reuseGeometricDecay

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
private theorem extrapolation_of_moment {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (hInv : IsUnit (1 - tBlock S)) (hT : ‖tBlock S‖ ≤ 1)
    (M N q d : ℕ) (hM : 0 < M) (hN : 0 < N) (hScale : 4 * resolventNorm S ≤ N)
    (k : J → ℕ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ j, b j = 1)
    (hSupport : ∀ j, k j ≤ d)
    (hMoment : (∑ j, (b j : ℂ) • (tBlock S) ^ k j) = (reuseG (tBlock S) N) ^ q) :
    let X : Matrix ι ι ℂ := ∑ j, (b j : ℂ) •
      ((((M + k j : ℕ) : ℂ) / (M : ℂ)) • reuseP S (M + k j) -
       ((k j : ℂ) / (M : ℂ)) • reuseP S (k j))
    ‖V - X‖ ≤ (2 * wComplexity Γ / M) * (1 / 2 : ℝ) ^ q ∧
      (∑ j, b j * (((M + k j : ℕ) : ℝ) / M + (k j : ℝ) / M)) ≤ 1 + 2 * (d : ℝ) / M := by
  classical
  dsimp only
  let T := tBlock S
  let E := eBlock S
  let G := reuseG T M
  let H := (reuseG T N) ^ q
  have hmassC : (∑ j, (b j : ℂ)) = 1 := by exact_mod_cast hmass
  have hsum : (∑ j, (b j : ℂ) • V) = V := by
    rw [← Finset.sum_smul, hmassC, one_smul]
  have hComm (l : ℕ) : Commute G (T ^ l) := by
    refine (Commute.sum_left (Finset.range M) (fun i => T ^ i) (T ^ l) ?_).smul_left _
    intro i _
    exact (Commute.refl T).pow_pow i l
  have hExpansion :
      V - (∑ j, (b j : ℂ) •
        ((((M + k j : ℕ) : ℂ) / (M : ℂ)) • reuseP S (M + k j) -
          ((k j : ℂ) / (M : ℂ)) • reuseP S (k j))) = E * G * H * Γ := by
    simp only [reuseShiftedWindow S V Γ hS M _ hM, smul_sub, Finset.sum_sub_distrib, hsum,
      sub_sub_cancel]
    change (∑ j, (b j : ℂ) • (E * (T ^ k j * G) * Γ)) = _
    have hmove (j : J) :
        (b j : ℂ) • (E * (T ^ k j * G) * Γ) =
        E * G * ((b j : ℂ) • (T ^ k j)) * Γ := by
      rw [← (hComm (k j)).eq, ← Matrix.mul_assoc E G, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_congr rfl fun j _ => hmove j, ← Matrix.sum_mul, ← Matrix.mul_sum, hMoment]
  have hEI : E * (1 - T)⁻¹ = V * Γᴴ := (lemma_2_7 S V Γ hS hInv).2.2.1.1
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := (lemma_2_7 S V Γ hS hInv).1.1
  have hClosed : E * G * H * Γ =
      ((M : ℂ)⁻¹) • (V * (Γᴴ * ((1 - T ^ M) * H * Γ))) := by
    change E * reuseG T M * H * Γ = _
    rw [(reuseGeometricDecay T M hM hT hInv).1, Matrix.mul_smul, ← Matrix.mul_assoc E, hEI]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hOne : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix κ κ ℂ)
    simp only [Matrix.conjTranspose_one, one_mul] at hh
    nlinarith [sq_nonneg (‖(1 : Matrix κ κ ℂ)‖ - 1)]
  have hPow (n : ℕ) : ‖T ^ n‖ ≤ 1 := by
    induction n with
    | zero => simpa only [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg T) hT)
  have hDifference : ‖(1 : Matrix κ κ ℂ) - T ^ M‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hPow M])
  have hH : ‖H‖ ≤ (1 / 2 : ℝ) ^ q :=
    (reuseGeometricDecay T N hN hT hInv).2.2 hScale q
  constructor
  · rw [hExpansion, hClosed, norm_smul, norm_inv, Complex.norm_natCast]
    rw [CStarRing.norm_mem_unitary_mul _ hV]
    calc
      _ ≤ (M : ℝ)⁻¹ * (‖Γᴴ‖ * (‖1 - T ^ M‖ * ‖H‖ * ‖Γ‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact norm_mul_le _ _
      _ ≤ (M : ℝ)⁻¹ * (‖Γ‖ * (2 * (1 / 2 : ℝ) ^ q * ‖Γ‖)) := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
      _ = _ := by unfold wComplexity; ring
  · have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM
    calc
      _ ≤ ∑ j, b j * (1 + 2 * (d : ℝ) / M) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hb j)
        have hk : (k j : ℝ) ≤ d := by exact_mod_cast hSupport j
        push_cast
        rw [add_div, div_self hMpos.ne']
        have hkl := div_le_div_of_nonneg_right hk hMpos.le
        rw [mul_div_assoc]
        linarith
      _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

set_option maxHeartbeats 600000 in
theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (hInv : IsUnit (1 - tBlock S)) (hT : ‖tBlock S‖ ≤ 1)
    (M N q : ℕ) (hM : 0 < M) (hN : 0 < N) (hScale : 4 * resolventNorm S ≤ N) :
    let k (j : Fin q → Fin N) : ℕ := ∑ i, (j i).val
    let b : ℝ := ((N : ℝ) ^ q)⁻¹
    let X : Matrix ι ι ℂ := ∑ j : Fin q → Fin N, (b : ℂ) •
      ((((M + k j : ℕ) : ℂ) / (M : ℂ)) • reuseP S (M + k j) -
       ((k j : ℂ) / (M : ℂ)) • reuseP S (k j))
    ‖V - X‖ ≤ (2 * wComplexity Γ / M) * (1 / 2 : ℝ) ^ q ∧
      (∑ j : Fin q → Fin N, b * (((M + k j : ℕ) : ℝ) / M + (k j : ℝ) / M)) ≤
        1 + 2 * ((q * (N - 1) : ℕ) : ℝ) / M := by
  classical
  dsimp only
  let k (j : Fin q → Fin N) : ℕ := ∑ i, (j i).val
  let b : ℝ := ((N : ℝ) ^ q)⁻¹
  have hnR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : 0 ≤ b := by positivity
  have hmass : (∑ _j : Fin q → Fin N, b) = 1 := by
    simp [b, mul_inv_cancel₀ (pow_ne_zero q hnR)]
  have hsupp (j : Fin q → Fin N) : k j ≤ q * (N - 1) := by
    calc
      _ ≤ ∑ _i : Fin q, (N - 1) := Finset.sum_le_sum fun i _ => by have h := (j i).isLt; omega
      _ = _ := by simp
  let T := tBlock S
  let B : Polynomial ℂ := ∑ i : Fin N, Polynomial.C ((N : ℂ)⁻¹) * Polynomial.X ^ i.val
  have hgen : B ^ q =
      ∑ j : Fin q → Fin N, Polynomial.C (b : ℂ) * Polynomial.X ^ k j := by
    unfold B
    rw [Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← map_pow]
    simp [b, k, inv_pow]
  have hB : Polynomial.aeval T B = reuseG T N := by
    simp only [B, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← Matrix.mul_sum, Finset.sum_fin_eq_sum_range, ← Algebra.smul_def]
    unfold reuseG
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  have hmoment : (∑ j : Fin q → Fin N, (b : ℂ) • T ^ k j) = (reuseG T N) ^ q := by
    have hh := congrArg (Polynomial.aeval T) hgen
    simpa [Algebra.smul_def, hB] using hh.symm
  exact extrapolation_of_moment S V Γ hS hInv hT M N q (q * (N - 1)) hM hN hScale
    k (fun _ => b) (fun _ => hb) hmass hsupp hmoment
