-- Prove2me | solution 1 for Suzuki2026.nm2_compressed_square
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:18:15.65066+00:00
-- url     : https://prove2.me/submissions/162016b4-52ed-40d5-be15-6b407261c468

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_37.hex_cf.Thm_Suzuki2026_clifford_relations
import Theorems.hex_bf.hex_ae.Thm_Suzuki2026_nm2_projector
import Mathlib

open Matrix

namespace SuzukiAuxM

/-! ### Abstract algebra in a complex algebra -/

theorem sandwich {R : Type*} [Ring R] [Algebra ℂ R] (L X : R) (k : ℂ)
    (hLL : L * L = 1) (h : L * X + X * L = k • (1:R)) :
    (1 + L) * X * (1 + L) = k • (1 + L) := by
  have hLX : L * X = k • (1:R) - X * L := eq_sub_of_add_eq h
  have hLXL : L * X * L = k • L - X := by
    rw [hLX, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hLL, mul_one]
  have e : (1 + L) * X * (1 + L) = X + (L * X + X * L) + L * X * L := by noncomm_ring
  rw [e, h, hLXL]
  module

theorem core {R : Type*} [Ring R] [Algebra ℂ R] (A B T X C D P : R) (c s : ℂ)
    (hAA : A * A = (2:ℂ) • A) (hBB : B * B = (2:ℂ) • B) (hAB : A * B = B * A)
    (hP : P = (1/4 : ℂ) • (A * B))
    (hATA : A * T * A = (2 * c) • A)
    (hBXB : B * X * B = (-(2 * Complex.I * s)) • B)
    (hBCB : B * C * B = 0)
    (hTX : T * X = C)
    (hDD : D * D = 1)
    (hDAD : D * A * D = A - (2 * c) • T)
    (hDBD : D * B * D = B - (2 * Complex.I * s) • X) :
    (P * D * P) * (P * D * P) = (1 - s * s - c * c) • P := by
  have hP' : P = (1/4 : ℂ) • (B * A) := by rw [hP, hAB]
  have hABA : A * B * A = (2:ℂ) • (A * B) := by
    rw [mul_assoc, ← hAB, ← mul_assoc, hAA, smul_mul_assoc]
  have hBAB : B * A * B = (2:ℂ) • (A * B) := by
    rw [mul_assoc, hAB, ← mul_assoc, hBB, smul_mul_assoc]
  have h4 : A * B = (4:ℂ) • P := by
    rw [hP, smul_smul]; norm_num
  have hPA : P * A = (2:ℂ) • P := by
    rw [hP, smul_mul_assoc, hABA]; module
  have hPB : P * B = (2:ℂ) • P := by
    rw [hP, smul_mul_assoc, mul_assoc, hBB, mul_smul_comm]; module
  have hBP : B * P = (2:ℂ) • P := by
    rw [hP, mul_smul_comm, ← mul_assoc, hBAB]; module
  have hPP : P * P = P := by
    have e : P * P = P * ((1/4:ℂ) • (A * B)) := by rw [← hP]
    rw [e, mul_smul_comm, ← mul_assoc, hPA, smul_mul_assoc, hPB]
    module
  have hPTP : P * T * P = c • P := by
    have e : P * T * P = ((1/4:ℂ) • (B * A)) * T * ((1/4:ℂ) • (A * B)) := by
      rw [← hP, ← hP']
    have e' : B * A * T * (A * B) = B * (A * T * A) * B := by simp only [mul_assoc]
    rw [e, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, e', hATA, mul_smul_comm,
      smul_mul_assoc, hBAB, hP]
    module
  have hPXP : P * X * P = (-(Complex.I * s)) • P := by
    have e : P * X * P = ((1/4:ℂ) • (A * B)) * X * ((1/4:ℂ) • (B * A)) := by
      rw [← hP, ← hP']
    have e' : A * B * X * (B * A) = A * (B * X * B) * A := by simp only [mul_assoc]
    rw [e, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, e', hBXB, mul_smul_comm,
      smul_mul_assoc, hABA, hP]
    module
  have hPCP : P * C * P = 0 := by
    have e : P * C * P = ((1/4:ℂ) • (A * B)) * C * ((1/4:ℂ) • (B * A)) := by
      rw [← hP, ← hP']
    have e' : A * B * C * (B * A) = A * (B * C * B) * A := by simp only [mul_assoc]
    rw [e, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, e', hBCB, mul_zero,
      zero_mul, smul_zero]
  have hDPD : D * P * D =
      (1/4:ℂ) • ((A - (2 * c) • T) * (B - (2 * Complex.I * s) • X)) := by
    have e : D * A * D * (D * B * D) = D * (A * B) * D := by
      calc D * A * D * (D * B * D) = D * A * (D * D) * B * D := by simp only [mul_assoc]
        _ = D * (A * B) * D := by rw [hDD, mul_one]; simp only [mul_assoc]
    rw [← hDAD, ← hDBD, e, hP, mul_smul_comm, smul_mul_assoc]
  have e0 : (P * D * P) * (P * D * P) = P * (D * P * D) * P := by
    calc (P * D * P) * (P * D * P) = P * D * (P * P) * D * P := by simp only [mul_assoc]
      _ = P * (D * P * D) * P := by rw [hPP]; simp only [mul_assoc]
  have e1 : P * (A * B) * P = (4:ℂ) • P := by
    rw [h4, mul_smul_comm, smul_mul_assoc, hPP, hPP]
  have e2 : P * (A * X) * P = (2 * (-(Complex.I * s))) • P := by
    rw [← mul_assoc, hPA, smul_mul_assoc, smul_mul_assoc, hPXP, smul_smul]
  have e3 : P * (T * B) * P = (2 * c) • P := by
    rw [mul_assoc, mul_assoc, hBP, mul_smul_comm, mul_smul_comm, ← mul_assoc, hPTP, smul_smul]
  have e4 : P * (T * X) * P = 0 := by rw [hTX, hPCP]
  have expand : P * ((A - (2 * c) • T) * (B - (2 * Complex.I * s) • X)) * P =
      P * (A * B) * P - (2 * Complex.I * s) • (P * (A * X) * P)
        - (2 * c) • (P * (T * B) * P)
        + ((2 * c) * (2 * Complex.I * s)) • (P * (T * X) * P) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    module
  rw [e0, hDPD, mul_smul_comm, smul_mul_assoc, expand, e1, e2, e3, e4]
  match_scalars
  linear_combination (s * s) * Complex.I_mul_I

end SuzukiAuxM

namespace SuzukiAuxN
open Suzuki2026

variable {n : ℕ}

/-- A real linear combination of the Clifford generators. -/
noncomputable def lin (a : Fin n → ℝ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ i, ((a i : ℝ) : ℂ) • T i

theorem TT_self (i : Fin n) : T i * T i = 1 := by
  have h := (clifford_relations i i).2
  rw [if_pos rfl, ← two_smul ℂ] at h
  exact smul_right_injective _ (two_ne_zero) h

theorem lin_T_anti (a : Fin n → ℝ) (i : Fin n) :
    lin a * T i + T i * lin a =
      (2 * ((a i : ℝ) : ℂ)) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  unfold lin
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have key : ∀ j : Fin n, ((a j : ℝ) : ℂ) • T j * T i + T i * ((a j : ℝ) : ℂ) • T j =
      if j = i then (2 * ((a i : ℝ) : ℂ)) • (1 : Matrix (Bits n) (Bits n) ℂ) else 0 := by
    intro j
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, (clifford_relations j i).2]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, smul_smul, mul_comm]
    · rw [if_neg h, if_neg h, smul_zero]
  simp_rw [key]
  rw [Finset.sum_ite_eq']
  simp

theorem chi_flip_self (i : Fin n) (x : Bits n) : chi i (Suzuki2026.flip x i) = - chi i x := by
  unfold chi
  simp only [Suzuki2026.flip, Function.update_self]
  cases x i <;> simp

theorem chi_flip_ne {i j : Fin n} (h : i ≠ j) (x : Bits n) :
    chi i (Suzuki2026.flip x j) = chi i x := by
  unfold chi
  simp only [Suzuki2026.flip, Function.update_of_ne h]

theorem D_mul_T_self (i : Fin n) : D i * T i = -(T i * D i) := by
  ext y x
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  show chi i y * (if y = Suzuki2026.flip x i then eta i x else 0) =
    -((if y = Suzuki2026.flip x i then eta i x else 0) * chi i x)
  split_ifs with h
  · rw [h, chi_flip_self]; ring
  · ring

theorem D_mul_T_ne {i j : Fin n} (h : i ≠ j) : D i * T j = T j * D i := by
  ext y x
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  show chi i y * (if y = Suzuki2026.flip x j then eta j x else 0) =
    (if y = Suzuki2026.flip x j then eta j x else 0) * chi i x
  split_ifs with h'
  · rw [h', chi_flip_ne h]; ring
  · ring

theorem D_mul_D (i : Fin n) : D i * D i = 1 := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal]
  have : (fun x => chi i x * chi i x) = fun _ : Bits n => (1:ℂ) := by
    funext x; unfold chi; split_ifs <;> norm_num
  rw [this, Matrix.diagonal_one]

theorem D_conj_T (i j : Fin n) :
    D i * T j * D i = T j - (if j = i then (2:ℂ) • T i else 0) := by
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, D_mul_T_self, Matrix.neg_mul, Matrix.mul_assoc, D_mul_D, Matrix.mul_one,
      two_smul]
    abel
  · rw [if_neg h, D_mul_T_ne (Ne.symm h), Matrix.mul_assoc, D_mul_D, Matrix.mul_one, sub_zero]

theorem D_conj_lin (a : Fin n → ℝ) (i : Fin n) :
    D i * lin a * D i = lin a - (2 * ((a i : ℝ) : ℂ)) • T i := by
  unfold lin
  rw [Finset.mul_sum, Finset.sum_mul]
  have key : ∀ j : Fin n, D i * ((a j : ℝ) : ℂ) • T j * D i =
      ((a j : ℝ) : ℂ) • T j - (if j = i then (2 * ((a i : ℝ) : ℂ)) • T i else 0) := by
    intro j
    rw [Matrix.mul_smul, Matrix.smul_mul, D_conj_T, smul_sub]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, smul_smul, mul_comm]
    · rw [if_neg h, if_neg h, smul_zero]
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem C_flip (i : Fin n) (x : Bits n) :
    ((-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)).card) =
      - ((-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card) := by
  cases hx : x i
  · have hset : (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)) =
        insert i (Finset.univ.filter (fun k : Fin n => x k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [Suzuki2026.flip, hx]
      · simp [Suzuki2026.flip, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]
    ring
  · have hset : (Finset.univ.filter (fun k : Fin n => x k = true)) =
        insert i (Finset.univ.filter (fun k : Fin n => Suzuki2026.flip x i k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [hx]
      · simp [Suzuki2026.flip, hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [Suzuki2026.flip, hx]), pow_succ]
    ring

theorem C_mul_T (i : Fin n) : Suzuki2026.C n * T i = -(T i * Suzuki2026.C n) := by
  ext y x
  simp only [Suzuki2026.C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  show _ * (if y = Suzuki2026.flip x i then eta i x else 0) =
    -((if y = Suzuki2026.flip x i then eta i x else 0) * _)
  split_ifs with h
  · rw [h, C_flip]; ring
  · ring

theorem C_mul_C : Suzuki2026.C n * Suzuki2026.C n = 1 := by
  unfold Suzuki2026.C
  rw [Matrix.diagonal_mul_diagonal]
  have : (fun x : Bits n =>
      (-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card *
        (-1 : ℂ) ^ (Finset.univ.filter (fun k : Fin n => x k = true)).card) = fun _ => (1:ℂ) := by
    funext x
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [this, Matrix.diagonal_one]

theorem C_mul_lin (a : Fin n → ℝ) : Suzuki2026.C n * lin a = -(lin a * Suzuki2026.C n) := by
  unfold lin
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, C_mul_T, Matrix.smul_mul, smul_neg]

theorem D_mul_C (i : Fin n) : D i * Suzuki2026.C n = Suzuki2026.C n * D i := by
  unfold D Suzuki2026.C
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

end SuzukiAuxN

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : AngleCond θ) (i : Fin n) :
    (Ptheta θ * D i * Ptheta θ) * (Ptheta θ * D i * Ptheta θ) = (1 - 2 / (n : ℂ)) • Ptheta θ := by
  obtain ⟨h11, hQQ, hcomm, -, -⟩ := nm2_projector hn θ hθ
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hL1 : L1 θ = SuzukiAuxN.lin (fun i => Real.sqrt (2 / n) * Real.cos (θ i)) := rfl
  have hL2 : L2 θ = SuzukiAuxN.lin (fun i => Real.sqrt (2 / n) * Real.sin (θ i)) := rfl
  have hCC : Suzuki2026.C n * Suzuki2026.C n = 1 := SuzukiAuxN.C_mul_C
  have hCT : Suzuki2026.C n * T i = -(T i * Suzuki2026.C n) := SuzukiAuxN.C_mul_T i
  have hCL2 : Suzuki2026.C n * L2 θ = -(L2 θ * Suzuki2026.C n) := by
    rw [hL2]; exact SuzukiAuxN.C_mul_lin _
  have hDD : D i * D i = 1 := SuzukiAuxN.D_mul_D i
  have hDC : D i * Suzuki2026.C n = Suzuki2026.C n * D i := SuzukiAuxN.D_mul_C i
  have hTT : T i * T i = 1 := SuzukiAuxN.TT_self i
  -- the two coefficients
  set c : ℂ := ((Real.sqrt (2 / n) * Real.cos (θ i) : ℝ) : ℂ) with hc
  set s : ℂ := ((Real.sqrt (2 / n) * Real.sin (θ i) : ℝ) : ℂ) with hs
  have hL1T : L1 θ * T i + T i * L1 θ = (2 * c) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    rw [hL1]; exact SuzukiAuxN.lin_T_anti _ i
  have hL2T : L2 θ * T i + T i * L2 θ = (2 * s) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    rw [hL2]; exact SuzukiAuxN.lin_T_anti _ i
  have hDL1 : D i * L1 θ * D i = L1 θ - (2 * c) • T i := by
    rw [hL1]; exact SuzukiAuxN.D_conj_lin _ i
  have hDL2 : D i * L2 θ * D i = L2 θ - (2 * s) • T i := by
    rw [hL2]; exact SuzukiAuxN.D_conj_lin _ i
  -- facts about Q2
  have hQX1 : Q2 θ * (T i * Suzuki2026.C n) = (-Complex.I) • (L2 θ * T i) := by
    unfold Q2
    rw [Matrix.smul_mul]
    have e : L2 θ * Suzuki2026.C n * (T i * Suzuki2026.C n) = -(L2 θ * T i) := by
      calc L2 θ * Suzuki2026.C n * (T i * Suzuki2026.C n)
          = L2 θ * (Suzuki2026.C n * T i) * Suzuki2026.C n := by simp only [Matrix.mul_assoc]
        _ = -(L2 θ * T i * (Suzuki2026.C n * Suzuki2026.C n)) := by
            rw [hCT]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(L2 θ * T i) := by rw [hCC, Matrix.mul_one]
    rw [e, smul_neg, neg_smul]
  have hQX2 : (T i * Suzuki2026.C n) * Q2 θ = (-Complex.I) • (T i * L2 θ) := by
    unfold Q2
    rw [Matrix.mul_smul]
    have e : T i * Suzuki2026.C n * (L2 θ * Suzuki2026.C n) = -(T i * L2 θ) := by
      calc T i * Suzuki2026.C n * (L2 θ * Suzuki2026.C n)
          = T i * (Suzuki2026.C n * L2 θ) * Suzuki2026.C n := by simp only [Matrix.mul_assoc]
        _ = -(T i * L2 θ * (Suzuki2026.C n * Suzuki2026.C n)) := by
            rw [hCL2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(T i * L2 θ) := by rw [hCC, Matrix.mul_one]
    rw [e, smul_neg, neg_smul]
  have hQX : Q2 θ * (T i * Suzuki2026.C n) + (T i * Suzuki2026.C n) * Q2 θ =
      (-(2 * Complex.I * s)) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    rw [hQX1, hQX2, ← smul_add, hL2T, smul_smul]
    congr 1; ring
  have hQC : Q2 θ * Suzuki2026.C n + Suzuki2026.C n * Q2 θ =
      (0:ℂ) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    unfold Q2
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hCC, Matrix.mul_one,
      ← Matrix.mul_assoc, hCL2, Matrix.neg_mul, Matrix.mul_assoc, hCC, Matrix.mul_one, smul_neg,
      add_neg_cancel, zero_smul]
  have hDQD : D i * Q2 θ * D i = Q2 θ - (2 * Complex.I * s) • (T i * Suzuki2026.C n) := by
    unfold Q2
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have e : D i * (L2 θ * Suzuki2026.C n) * D i = (D i * L2 θ * D i) * Suzuki2026.C n := by
      calc D i * (L2 θ * Suzuki2026.C n) * D i
          = D i * L2 θ * (Suzuki2026.C n * D i) := by simp only [Matrix.mul_assoc]
        _ = (D i * L2 θ * D i) * Suzuki2026.C n := by rw [← hDC]; simp only [Matrix.mul_assoc]
    rw [e, hDL2, sub_mul, Matrix.smul_mul, smul_sub, smul_smul]
    congr 2; ring
  -- assemble
  have hAA : (1 + L1 θ) * (1 + L1 θ) = (2:ℂ) • (1 + L1 θ) := by
    rw [mul_add, add_mul, add_mul, h11, one_mul, mul_one, one_mul, two_smul]; abel
  have hBB : (1 + Q2 θ) * (1 + Q2 θ) = (2:ℂ) • (1 + Q2 θ) := by
    rw [mul_add, add_mul, add_mul, hQQ, one_mul, mul_one, one_mul, two_smul]; abel
  have hAB : (1 + L1 θ) * (1 + Q2 θ) = (1 + Q2 θ) * (1 + L1 θ) := by
    rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, hcomm]
    simp only [one_mul, mul_one]
    abel
  have hATA := SuzukiAuxM.sandwich (L1 θ) (T i) (2 * c) h11 hL1T
  have hBXB := SuzukiAuxM.sandwich (Q2 θ) (T i * Suzuki2026.C n) (-(2 * Complex.I * s)) hQQ hQX
  have hBCB : (1 + Q2 θ) * Suzuki2026.C n * (1 + Q2 θ) = 0 := by
    have h := SuzukiAuxM.sandwich (Q2 θ) (Suzuki2026.C n) 0 hQQ hQC
    rw [zero_smul] at h
    exact h
  have hTX : T i * (T i * Suzuki2026.C n) = Suzuki2026.C n := by
    rw [← Matrix.mul_assoc, hTT, Matrix.one_mul]
  have hDAD : D i * (1 + L1 θ) * D i = (1 + L1 θ) - (2 * c) • T i := by
    rw [mul_add, add_mul, mul_one, hDD, hDL1]; abel
  have hDBD : D i * (1 + Q2 θ) * D i =
      (1 + Q2 θ) - (2 * Complex.I * s) • (T i * Suzuki2026.C n) := by
    rw [mul_add, add_mul, mul_one, hDD, hDQD]; abel
  have hmain := SuzukiAuxM.core (1 + L1 θ) (1 + Q2 θ) (T i) (T i * Suzuki2026.C n)
    (Suzuki2026.C n) (D i) (Ptheta θ) c s hAA hBB hAB rfl hATA hBXB hBCB hTX hDD hDAD hDBD
  rw [hmain]
  congr 1
  have hsq : Real.sqrt (2 / n) * Real.sqrt (2 / n) = 2 / n := Real.mul_self_sqrt (by positivity)
  have hreal : (Real.sqrt (2 / n) * Real.sin (θ i)) * (Real.sqrt (2 / n) * Real.sin (θ i)) +
      (Real.sqrt (2 / n) * Real.cos (θ i)) * (Real.sqrt (2 / n) * Real.cos (θ i)) = 2 / n := by
    have h1 := Real.sin_sq_add_cos_sq (θ i)
    linear_combination (Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) * hsq + (2 / n) * h1
  have hcplx : s * s + c * c = 2 / (n : ℂ) := by
    rw [hc, hs]
    have := congrArg (fun r : ℝ => (r : ℂ)) hreal
    push_cast at this ⊢
    exact this
  linear_combination -hcplx
