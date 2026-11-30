-- Prove2me | solution 1 for DetANN.Thm11.outer_qry_time
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T14:46:24.872276+00:00
-- url     : https://prove2.me/submissions/f29658db-9910-4af9-b130-da3525796551

import Mathlib
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy


-- ===== T11_Math =====
namespace DetANN.Thm11

open Finset

lemma theta0_pos : 0 < theta0 := by unfold theta0; positivity

lemma theta0_lt_one : theta0 < 1 := by
  unfold theta0
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- `walkLen ε` is the least `ℓ` with `θ₀^ℓ ≤ ε/200`, which is what the outer program computes. -/
lemma walkLen_le_iff (ε : ℝ) (hε : 0 < ε) (ℓ : ℕ) : walkLen ε ≤ ℓ ↔ theta0 ^ ℓ ≤ ε / 200 := by
  have hθ := theta0_pos
  have hb : 1 < 1 / theta0 := by rw [lt_div_iff₀ hθ, one_mul]; exact theta0_lt_one
  unfold walkLen
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hb (by positivity), Real.rpow_natCast, one_div, inv_pow]
  rw [le_inv_comm₀ (by positivity) (by positivity), inv_div]

end DetANN.Thm11

-- ===== T11_QryTime =====
namespace DetANN.Thm11

open DetANN

lemma qtheta0_sq : theta0 ^ 2 = 25 / 32 := by
  unfold theta0; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma qtheta0_pow24 : theta0 ^ 24 ≤ 1 / 16 := by
  rw [show 24 = 2 * 12 from rfl, pow_mul, qtheta0_sq]; norm_num

/-- `16^ℓ ≤ 16 (200/ε)^{24}`. -/
lemma qwalk16_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : (16 : ℝ) ^ walkLen ε ≤ 16 * (200 * ε⁻¹) ^ 24 := by
  have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
  have hp : 0 < (200 * ε⁻¹) ^ 24 := by positivity
  rcases Nat.eq_zero_or_pos (walkLen ε) with h | h
  · rw [h, pow_zero]
    have : (1 : ℝ) ≤ (200 * ε⁻¹) ^ 24 := one_le_pow₀ (by linarith)
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, walkLen ε = j + 1 := ⟨walkLen ε - 1, by omega⟩
    have hnot : ¬ walkLen ε ≤ j := by omega
    rw [walkLen_le_iff ε hε j] at hnot
    push_neg at hnot
    have h1 : (ε / 200) ^ 24 < (theta0 ^ j) ^ 24 := pow_lt_pow_left₀ hnot (by positivity) (by norm_num)
    have h2 : (theta0 ^ j) ^ 24 = (theta0 ^ 24) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (theta0 ^ 24) ^ j ≤ (1 / 16 : ℝ) ^ j :=
      pow_le_pow_left₀ (by have := theta0_pos; positivity) qtheta0_pow24 j
    have h4 : (16 : ℝ) ^ j * (1 / 16) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h5 : (16 : ℝ) ^ j * (ε / 200) ^ 24 < 1 := by
      calc (16 : ℝ) ^ j * (ε / 200) ^ 24 < 16 ^ j * (1 / 16) ^ j :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 1 := h4
    have h6 : (ε / 200) ^ 24 * (200 * ε⁻¹) ^ 24 = 1 := by
      rw [← mul_pow, show ε / 200 * (200 * ε⁻¹) = 1 by field_simp, one_pow]
    have h7 : (16 : ℝ) ^ j ≤ (200 * ε⁻¹) ^ 24 := by
      have := mul_lt_mul_of_pos_right h5 hp
      rw [mul_assoc, h6, mul_one, one_mul] at this
      exact this.le
    rw [hj, pow_succ]
    linarith

/-- `p₀ ≤ 5 log₂ n`. -/
lemma qp0_le_log (N dp n : ℕ) (hn : 2 ≤ n) (hN : N ≤ n * n) (hd : dp ≤ 2 * n) :
    (momentOrder N dp : ℝ) ≤ 5 * Real.logb 2 n := by
  unfold momentOrder
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hn'
  have hx : (8 * N * dp : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by
    have a1 : (N : ℝ) ≤ n * n := by exact_mod_cast hN
    have a2 : (dp : ℝ) ≤ 2 * n := by exact_mod_cast hd
    have a3 : (0 : ℝ) ≤ N := by positivity
    have a4 : (0 : ℝ) ≤ dp := by positivity
    have : (N : ℝ) * dp ≤ (n * n) * (2 * n) := mul_le_mul a1 a2 a4 (by positivity)
    nlinarith
  have hlog : Real.logb 4 (8 * N * dp) ≤ 2 + 3 / 2 * Real.logb 2 n := by
    rcases (show (0 : ℝ) ≤ 8 * N * dp by positivity).eq_or_lt with h0 | h0
    · rw [← h0, Real.logb_zero]; linarith
    · calc Real.logb 4 (8 * N * dp) ≤ Real.logb 4 (16 * (n : ℝ) ^ 3) :=
            Real.logb_le_logb_of_le (by norm_num) h0 hx
        _ = 2 + 3 / 2 * Real.logb 2 n := by
          have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          rw [Real.logb, Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (16 : ℝ) = 2 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
          field_simp; ring
  have h1 : ⌈Real.logb 4 (8 * N * dp)⌉₊ ≤ ⌈2 + 3 / 2 * Real.logb 2 n⌉₊ := Nat.ceil_mono hlog
  have h2 : (⌈2 + 3 / 2 * Real.logb 2 n⌉₊ : ℝ) < 2 + 3 / 2 * Real.logb 2 n + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h3 : (⌈Real.logb 4 (8 * N * dp)⌉₊ : ℝ) ≤ ⌈2 + 3 / 2 * Real.logb 2 n⌉₊ := by exact_mod_cast h1
  push_cast
  linarith

lemma qdiffSet_card_le {d n : ℕ} (k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin d)) :
    (diffSet k P).card ≤ n * n := by
  unfold diffSet
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  simp

/-- The arithmetic of the bound. `E = ε⁻¹`, `Λ = 1 + log n`, `D = 2^k`, `W = 16^ℓ`. -/
lemma qtime_arith (d D E Λ L W kk I n3 Cp A B : ℝ) (hd : 1 ≤ d) (hD0 : 0 ≤ D) (hDd : D ≤ 2 * d)
    (hE : 1 ≤ E) (hΛ : 1 ≤ Λ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hL0 : 0 ≤ L) (hL : L ≤ A * E ^ 4 * Λ)
    (hW0 : 0 ≤ W) (hW : W ≤ B * E ^ 24) (hk0 : 0 ≤ kk) (hk : 1 + kk ≤ 2 * Λ) (hn3 : 0 ≤ n3) (hCp : 0 ≤ Cp)
    (hI0 : 0 ≤ I) (hI : I ≤ Cp * (W * L) ^ 2 * (101 * E * Λ) ^ 2) :
    8 * d + 2 * (82 * (L * D * (1 + kk))) + 38 + D * (W * (7 * L + 10) + 2 * n3 + 2 * I + 11 * d + 23) ≤
      (114 + 656 * A + 34 * A * B + 4 * n3 + 40804 * Cp * A ^ 2 * B ^ 2) * (d ^ 2 + d * E ^ 58 * Λ ^ 58) := by
  have hE0 : 0 < E := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hd0 : 0 < d := by linarith
  set F := d * E ^ 58 * Λ ^ 58 with hF
  have hEp : ∀ j ≤ 58, E ^ j ≤ E ^ 58 := fun j hj => pow_le_pow_right₀ hE hj
  have hΛp : ∀ j ≤ 58, Λ ^ j ≤ Λ ^ 58 := fun j hj => pow_le_pow_right₀ hΛ hj
  have hdF : d ≤ F := by
    have h1 : 1 ≤ E ^ 58 * Λ ^ 58 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) (one_le_pow₀ hΛ)
    rw [hF, mul_assoc]; nlinarith
  have hEL : 1 ≤ A * E ^ 4 * Λ := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := 4) hE)) hΛ
    simpa [mul_assoc] using this
  have hmono : ∀ a b : ℕ, a ≤ 58 → b ≤ 58 → d * E ^ a * Λ ^ b ≤ F := fun a b ha hb => by
    rw [hF]; exact mul_le_mul (mul_le_mul_of_nonneg_left (hEp a ha) hd0.le) (hΛp b hb) (by positivity) (by positivity)
  -- terms
  have c1 : 8 * d + 38 ≤ 46 * d ^ 2 := by nlinarith
  have c2 : D * (11 * d + 23) ≤ 68 * d ^ 2 := by
    calc D * (11 * d + 23) ≤ (2 * d) * (34 * d) := by gcongr; linarith
      _ = 68 * d ^ 2 := by ring
  have c3 : 2 * (82 * (L * D * (1 + kk))) ≤ 656 * A * F := by
    calc 2 * (82 * (L * D * (1 + kk))) ≤ 2 * (82 * ((A * E ^ 4 * Λ) * (2 * d) * (2 * Λ))) := by gcongr
      _ = 656 * A * (d * E ^ 4 * Λ ^ 2) := by ring
      _ ≤ 656 * A * F := by gcongr; exact hmono 4 2 (by norm_num) (by norm_num)
  have c4 : D * (W * (7 * L + 10)) ≤ 34 * A * B * F := by
    calc D * (W * (7 * L + 10)) ≤ (2 * d) * ((B * E ^ 24) * (17 * (A * E ^ 4 * Λ))) := by gcongr; linarith
      _ = 34 * A * B * (d * E ^ 28 * Λ) := by ring
      _ ≤ 34 * A * B * F := by gcongr; simpa using hmono 28 1 (by norm_num) (by norm_num)
  have c5 : D * (2 * n3) ≤ 4 * n3 * F := by
    calc D * (2 * n3) ≤ (2 * d) * (2 * n3) := by gcongr
      _ = 4 * n3 * d := by ring
      _ ≤ 4 * n3 * F := by gcongr
  have c6 : D * (2 * I) ≤ 40804 * Cp * A ^ 2 * B ^ 2 * F := by
    have hWL : W * L ≤ A * B * E ^ 28 * Λ := by
      calc W * L ≤ (B * E ^ 24) * (A * E ^ 4 * Λ) := by gcongr
        _ = A * B * E ^ 28 * Λ := by ring
    calc D * (2 * I) ≤ (2 * d) * (2 * (Cp * (A * B * E ^ 28 * Λ) ^ 2 * (101 * E * Λ) ^ 2)) := by
          gcongr; exact hI.trans (by gcongr)
      _ = 40804 * Cp * A ^ 2 * B ^ 2 * (d * E ^ 58 * Λ ^ 4) := by ring
      _ ≤ 40804 * Cp * A ^ 2 * B ^ 2 * F := by gcongr; exact hmono 58 4 (by norm_num) (by norm_num)
  have hF0 : 0 ≤ F := by positivity
  have e : 8 * d + 2 * (82 * (L * D * (1 + kk))) + 38 + D * (W * (7 * L + 10) + 2 * n3 + 2 * I + 11 * d + 23) =
      (8 * d + 38) + D * (11 * d + 23) + 2 * (82 * (L * D * (1 + kk))) + D * (W * (7 * L + 10)) + D * (2 * n3) +
        D * (2 * I) := by ring
  rw [e]
  nlinarith [mul_nonneg hn3 hF0, mul_nonneg (mul_nonneg (mul_nonneg hCp (sq_nonneg A)) (sq_nonneg B)) hF0,
    mul_nonneg hA0.le hF0, mul_nonneg (mul_nonneg hA0.le hB0.le) hF0, sq_nonneg d]

/-- **The query time bound.** -/
lemma outer_qry_time (c0 n3 Cp : ℕ) : ∃ Cq Kq : ℕ, ∀ d n k : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n → 2 ^ k < 2 * d →
    ∀ (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ), 0 < ε → ε < 1 → ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ ≤ 2 * c0 + 1 →
      ((8 * d + 2 * TE (annReps C₀ k P ε) k + 38 + 2 ^ k * (16 ^ walkLen ε * (7 * annReps C₀ k P ε + 10) +
          2 * n3 + 2 * ⌊innerQT Cp C₀ k P ε⌋₊ + 11 * d + 23) : ℕ) : ℝ) ≤
        (Cq : ℝ) * ((d : ℝ) ^ 2 + d * ε⁻¹ ^ Kq * (1 + Real.log n) ^ Kq) := by
  refine ⟨114 + 656 * (8 * 10 ^ 12 * (2 * c0 + 1) + 1) + 34 * (8 * 10 ^ 12 * (2 * c0 + 1) + 1) * (16 * 200 ^ 24) +
    4 * n3 + 40804 * Cp * (8 * 10 ^ 12 * (2 * c0 + 1) + 1) ^ 2 * (16 * 200 ^ 24) ^ 2, 58,
    fun d n k hd hdn hn hk2 P ε hε hε1 C₀ hC0 hC0u => ?_⟩
  have hE : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1.le
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hΛ : (1 : ℝ) ≤ 1 + Real.log n := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hl2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  -- D = 2^k ≤ 2d
  have hDd : (2 : ℝ) ^ k ≤ 2 * d := by exact_mod_cast hk2.le
  -- 1 + k ≤ 2Λ
  have hkk : 1 + (k : ℝ) ≤ 2 * (1 + Real.log n) := by
    have h0 : (2 : ℝ) ^ k < 2 * d := by exact_mod_cast hk2
    have h1 : (2 : ℝ) ^ k < 2 * n := lt_of_lt_of_le h0 (by linarith)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h2
    by_cases hk1 : (k : ℝ) ≤ 1
    · linarith
    · have hk1' : 1 < (k : ℝ) := not_le.1 hk1
      nlinarith
  -- L ≤ A E⁴ Λ
  have hp0 : (momentOrder (diffSet k P).card (2 ^ k) : ℝ) ≤ 8 * Real.log n := by
    have h := qp0_le_log (diffSet k P).card (2 ^ k) n hn (qdiffSet_card_le k P) (by omega)
    have e : Real.logb 2 n = Real.log n / Real.log 2 := rfl
    rw [e] at h
    have h3 : 5 * (Real.log n / Real.log 2) ≤ 8 * Real.log n := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hτ : ((annTau ε) ^ 2)⁻¹ = 10 ^ 12 * ε⁻¹ ^ 4 := by unfold annTau; field_simp
  have hL : (annReps C₀ k P ε : ℝ) ≤ (8 * 10 ^ 12 * (2 * c0 + 1) + 1 : ℝ) * ε⁻¹ ^ 4 * (1 + Real.log n) := by
    have h0 : 0 ≤ C₀ * ((annTau ε) ^ 2)⁻¹ * (momentOrder (diffSet k P).card (2 ^ k) : ℝ) := by
      rw [hτ]; positivity
    have h1 : (annReps C₀ k P ε : ℝ) < C₀ * ((annTau ε) ^ 2)⁻¹ * (momentOrder (diffSet k P).card (2 ^ k) : ℝ) + 1 :=
      Nat.ceil_lt_add_one h0
    have hE4 : 1 ≤ ε⁻¹ ^ 4 := one_le_pow₀ hE
    have hE4Λ : 1 ≤ ε⁻¹ ^ 4 * (1 + Real.log n) := one_le_mul_of_one_le_of_one_le hE4 hΛ
    have h2 : C₀ * ((annTau ε) ^ 2)⁻¹ * (momentOrder (diffSet k P).card (2 ^ k) : ℝ) ≤
        (2 * c0 + 1) * (10 ^ 12 * ε⁻¹ ^ 4) * (8 * (1 + Real.log n)) := by
      rw [hτ]; gcongr; linarith
    have e : (8 * 10 ^ 12 * (2 * c0 + 1) + 1 : ℝ) * ε⁻¹ ^ 4 * (1 + Real.log n) =
        (2 * c0 + 1) * (10 ^ 12 * ε⁻¹ ^ 4) * (8 * (1 + Real.log n)) + ε⁻¹ ^ 4 * (1 + Real.log n) := by ring
    rw [e]; linarith
  -- 16^ℓ ≤ B E²⁴
  have hW : (16 : ℝ) ^ walkLen ε ≤ (16 * 200 ^ 24 : ℝ) * ε⁻¹ ^ 24 := by
    have := qwalk16_le ε hε hε1
    rw [mul_pow, ← mul_assoc] at this; exact this
  -- the log and the inner query time
  have hlog : Real.log (n / (ε / 100)) ≤ 101 * ε⁻¹ * (1 + Real.log n) := by
    have e : (n : ℝ) / (ε / 100) = 100 * n * ε⁻¹ := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have a1 : Real.log 100 ≤ 99 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num); linarith
    have a2 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    nlinarith
  have hlog0 : 0 ≤ Real.log (n / (ε / 100)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hQ0 : 0 ≤ innerQT Cp C₀ k P ε := by unfold innerQT; positivity
  have hI : (⌊innerQT Cp C₀ k P ε⌋₊ : ℝ) ≤ (Cp : ℝ) * ((16 : ℝ) ^ walkLen ε * annReps C₀ k P ε) ^ 2 *
      (101 * ε⁻¹ * (1 + Real.log n)) ^ 2 := by
    refine (Nat.floor_le hQ0).trans ?_
    unfold innerQT; push_cast
    gcongr
  have key := qtime_arith d (2 ^ k) ε⁻¹ (1 + Real.log n) (annReps C₀ k P ε) ((16 : ℝ) ^ walkLen ε) k
    (⌊innerQT Cp C₀ k P ε⌋₊) n3 Cp (8 * 10 ^ 12 * (2 * c0 + 1) + 1) (16 * 200 ^ 24) hd' (by positivity) hDd hE hΛ
    (by have : (0 : ℝ) ≤ c0 := by positivity
        linarith) (by norm_num) (by positivity) hL (by positivity) hW (by positivity) hkk (by positivity)
    (by positivity) (by positivity) hI
  unfold TE; push_cast
  convert key using 1
  all_goals (push_cast; ring)

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_qry_time := @DetANN.Thm11.outer_qry_time
