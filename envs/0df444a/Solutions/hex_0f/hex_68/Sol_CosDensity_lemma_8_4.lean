-- Prove2me | solution 1 for CosDensity.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:48:29.807303+00:00
-- url     : https://prove2.me/submissions/19bd55a9-1eff-4cb5-afea-bf52e715ad05

import Mathlib
import Definitions.hex_28.hex_dd.Def_CosDensity_Stream
import Definitions.hex_fc.hex_84.Def_CosDensity_HardInstance

open scoped RealInnerProductSpace
open CosDensity

theorem cd84_code_code {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪codeVec x, codeVec y⟫ = ⟪x, y⟫ := by
  simp only [codeVec, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp

theorem cd84_code_single {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (b : Fin 4) (hb : b ≠ 0)
    (c : Fin m) : ⟪codeVec x, EuclideanSpace.single (b, c) (1 : ℝ)⟫ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [codeVec, hb]

theorem cd84_single_single {m : ℕ} (b b' : Fin 4) (c c' : Fin m) :
    ⟪(EuclideanSpace.single (b, c) (1 : ℝ) : Amb m), EuclideanSpace.single (b', c') (1 : ℝ)⟫ =
      if (b, c) = (b', c') then 1 else 0 := by
  rw [EuclideanSpace.inner_single_right]
  by_cases h : (b, c) = (b', c')
  · simp [h]
  · simp [Ne.symm h, h]

theorem cd84_inner {N m : ℕ} (p : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin m))
    (χ : Fin N → Fin m) (i i' : Fin N) (j k : ℕ) (σ τ : Bool) :
    ⟪gadgetVec p a χ i j σ, gadgetVec p a χ i' k τ⟫ =
      level p j * level p k * ⟪a i, a i'⟫ +
        (if χ i = χ i' then lam ^ 2 + signR σ * balCoef p j * (signR τ * balCoef p k) else 0) := by
  have h01 : (1 : Fin 4) ≠ 0 := by decide
  have h02 : (2 : Fin 4) ≠ 0 := by decide
  simp only [gadgetVec, anchorVec, balVec, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, cd84_code_code, cd84_code_single _ _ h01, cd84_code_single _ _ h02,
    real_inner_comm (codeVec _) (EuclideanSpace.single _ _), cd84_single_single,
    RCLike.conj_to_real, Prod.mk.injEq]
  by_cases h : χ i = χ i' <;> simp [h] <;> ring

theorem cd84_level_bounds (p j : ℕ) (hp : 2 < p) (hj : j ≤ p) :
    0 < level p j ∧ level p j ≤ 9 / 20 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hjp : (j : ℝ) ≤ p := by exact_mod_cast hj
  have hh : (j : ℝ) * hstep p ≤ 2 / 5 := by
    unfold hstep
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold level t0 hstep; positivity
  · unfold level t0; linarith

theorem cd84_lam_sq : lam ^ 2 = 2 / 3 := by
  unfold lam; rw [Real.sq_sqrt]; norm_num

theorem cd84_balCoef_sq (p j : ℕ) (hp : 2 < p) (hj : j ≤ p) :
    balCoef p j ^ 2 = 1 - lam ^ 2 - level p j ^ 2 := by
  obtain ⟨h0, h1⟩ := cd84_level_bounds p j hp hj
  unfold balCoef; rw [Real.sq_sqrt]; rw [cd84_lam_sq]; nlinarith

theorem cd84_balCoef_le (p j : ℕ) (hp : 2 < p) (hj : j ≤ p) :
    0 ≤ balCoef p j ∧ balCoef p j ^ 2 ≤ 1 / 3 := by
  obtain ⟨h0, _⟩ := cd84_level_bounds p j hp hj
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [cd84_balCoef_sq p j hp hj, cd84_lam_sq]; nlinarith

theorem cd84_signR_sq (σ : Bool) : signR σ ^ 2 = 1 := by
  cases σ <;> simp [signR]

theorem solution {N m : ℕ} (p : ℕ) (hp : 2 < p) (a : Fin N → EuclideanSpace ℝ (Fin m))
    (χ : Fin N → Fin m) (ha : IsUnitNonnegCode a) :
    (∀ (i i' : Fin N) (j k : ℕ) (σ τ : Bool), j ≤ p → k ≤ p →
      0 ≤ ⟪gadgetVec p a χ i j σ, gadgetVec p a χ i' k τ⟫) ∧
    ∀ (i : Fin N) (j : ℕ) (σ : Bool), j ≤ p → ‖gadgetVec p a χ i j σ‖ = 1 := by
  refine ⟨fun i i' j k σ τ hj hk => ?_, fun i j σ hj => ?_⟩
  · rw [cd84_inner]
    have hai : 0 ≤ ⟪a i, a i'⟫ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg ((ha i').2 x) ((ha i).2 x)
    obtain ⟨hj0, _⟩ := cd84_level_bounds p j hp hj
    obtain ⟨hk0, _⟩ := cd84_level_bounds p k hp hk
    have hcode : 0 ≤ level p j * level p k * ⟪a i, a i'⟫ := by positivity
    split_ifs
    · obtain ⟨bj0, bj⟩ := cd84_balCoef_le p j hp hj
      obtain ⟨bk0, bk⟩ := cd84_balCoef_le p k hp hk
      have hs := cd84_signR_sq σ
      have ht := cd84_signR_sq τ
      have key : (signR σ * balCoef p j * (signR τ * balCoef p k)) ^ 2 ≤ (1 / 3) ^ 2 := by
        rw [show (signR σ * balCoef p j * (signR τ * balCoef p k)) ^ 2 =
          signR σ ^ 2 * signR τ ^ 2 * (balCoef p j ^ 2 * balCoef p k ^ 2) by ring, hs, ht]
        nlinarith [mul_le_mul bj bk (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have := (abs_le_of_sq_le_sq' key (by norm_num)).1
      rw [cd84_lam_sq]
      linarith
    · simpa using hcode
  · have hin : ⟪gadgetVec p a χ i j σ, gadgetVec p a χ i j σ⟫ = 1 := by
      rw [cd84_inner, if_pos rfl, real_inner_self_eq_norm_sq, (ha i).1,
        show signR σ * balCoef p j * (signR σ * balCoef p j) =
          signR σ ^ 2 * balCoef p j ^ 2 by ring, cd84_signR_sq, cd84_balCoef_sq p j hp hj]
      ring
    rw [real_inner_self_eq_norm_sq] at hin
    have := norm_nonneg (gadgetVec p a χ i j σ)
    nlinarith
