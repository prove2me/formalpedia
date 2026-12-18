-- Prove2me | solution 2 for TolProdTest.lemma_3_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:23:49.424574+00:00
-- url     : https://prove2.me/submissions/56d02b59-5484-40c7-8e7b-7d609c52d93c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_a3.hex_dd.Def_TolProdTest_protoT
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_23.hex_20.Thm_TolProdTest_claim_2_1
import Theorems.hex_52.hex_e6.Thm_TolProdTest_corollary_3_2
import Theorems.hex_c6.hex_e4.Thm_TolProdTest_corollary_3_5

set_option autoImplicit false

open Matrix

open TolProdTest

namespace L37Aux

lemma eta_pos (a b : ℝ) (hab : b < a) : 0 < protoEta a b := by unfold protoEta; linarith

lemma eta_le_c (a b : ℝ) (hb : 0 ≤ b) : protoEta a b ≤ protoC a b := by
  unfold protoEta protoC; linarith

lemma q_ge (a b : ℝ) : (13 : ℝ) ≤ protoQ a b := by
  unfold protoQ; exact_mod_cast le_max_left _ _

lemma R_ge (a b : ℝ) (hab : b < a) : (1 : ℝ) ≤ protoR a b := by
  unfold protoR
  have : 0 < 4 * (protoQ a b : ℝ) / protoEta a b := by
    have := q_ge a b; have := eta_pos a b hab; positivity
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'

/-- the expression whose ceiling is `k` -/
noncomputable def kexpr (a b x : ℝ) : ℝ :=
  8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * x / protoEta a b *
    Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * x / protoEta a b)

lemma log_arg_ge (a b x : ℝ) (hab : b < a) (hx : protoEta a b ≤ x) :
    1 < Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * x / protoEta a b) := by
  have hη := eta_pos a b hab
  have hq := q_ge a b
  have he : (2:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
  have hx0 : 0 < x := by linarith
  rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hη]
  have h3 : 8 * Real.exp 1 * (protoQ a b : ℝ) * protoEta a b ≤
      8 * Real.exp 1 * (protoQ a b : ℝ) * x :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have h4 : Real.exp 1 * protoEta a b < 8 * Real.exp 1 * (protoQ a b : ℝ) * protoEta a b := by
    have : 0 < Real.exp 1 * protoEta a b := by positivity
    nlinarith
  linarith

lemma kexpr_mono (a b x y : ℝ) (hab : b < a) (hx : protoEta a b ≤ x) (hxy : x ≤ y) :
    kexpr a b x ≤ kexpr a b y := by
  have hη := eta_pos a b hab
  have hq := q_ge a b
  have hR := R_ge a b hab
  unfold kexpr
  have hlx := log_arg_ge a b x hab hx
  apply mul_le_mul
  · apply div_le_div_of_nonneg_right _ hη.le
    apply mul_le_mul_of_nonneg_left hxy; positivity
  · apply Real.log_le_log
    · have : 0 < x := by linarith
      positivity
    · apply div_le_div_of_nonneg_right _ hη.le
      apply mul_le_mul_of_nonneg_left hxy; positivity
  · linarith
  · have : 0 < y := by linarith
    positivity

lemma k_ge_two (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) : 2 ≤ protoK a b := by
  have hη := eta_pos a b hab
  have hc := eta_le_c a b hb
  have hq := q_ge a b
  have hR := R_ge a b hab
  have hl := log_arg_ge a b (protoC a b) hab hc
  have h1 : (1 : ℝ) < kexpr a b (protoC a b) := by
    unfold kexpr
    have h2 : 1 ≤ protoC a b / protoEta a b := by rw [le_div_iff₀ hη]; linarith
    have h3 : (1 : ℝ) ≤ 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * protoC a b / protoEta a b := by
      rw [mul_div_assoc]
      have : (1:ℝ) ≤ 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) := by nlinarith
      nlinarith
    nlinarith
  have : (1 : ℕ) < protoK a b := by
    unfold protoK; rw [Nat.lt_ceil]; push_cast; exact h1
  omega

lemma fprod_nonneg {n d : ℕ} (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ fprod ρ := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro x ⟨π, -, rfl⟩
  exact hρ.1.re_dotProduct_nonneg _

end L37Aux

open L37Aux in
theorem solution (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) {n d : ℕ} (hn : 1 ≤ n)
    (hd : 2 ≤ d) (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (a ≤ fprod ρ → protoPY a b ≤ zk ρ (protoK a b)) ∧
      (fprod ρ ≤ b → zk ρ (protoK a b) ≤ protoPN a b) := by
  have hk2 := k_ge_two a b hb hab
  constructor
  · intro h
    have h21 := claim_2_1 hn hd (protoK a b) hk2 ρ hρ
    have : a ^ protoK a b ≤ fprod ρ ^ protoK a b :=
      pow_le_pow_left₀ (by linarith) h _
    unfold protoPY; linarith
  · intro h
    have hη := eta_pos a b hab
    have hc := eta_le_c a b hb
    have hq := q_ge a b
    have hfp := fprod_nonneg ρ hρ
    set ε := protoC a b ^ 2 - b ^ 2 with hεdef
    have hε : 0 < ε := by
      rw [hεdef]; unfold protoC; nlinarith
    have hc1 : protoC a b ≤ 1 := by unfold protoC; linarith
    have hε1 : ε ≤ 1 := by
      rw [hεdef]; have : 0 ≤ protoC a b := by linarith
      nlinarith
    have h32 := (corollary_3_2 hn hd ε hε hε1 ρ hρ).2
    have hQ : protoQ a b = max 13 ⌈3 / ε⌉₊ := rfl
    rw [← hQ] at h32
    have hfq : fq (protoQ a b) ρ ≤ protoC a b := by
      have : fq (protoQ a b) ρ ^ 2 ≤ protoC a b ^ 2 := by nlinarith
      nlinarith [sq_nonneg (fq (protoQ a b) ρ + protoC a b)]
    have hmax : max (fq (protoQ a b) ρ) (protoEta a b) ≤ protoC a b := max_le hfq hc
    have hη1 : protoEta a b ≤ 1 := by linarith
    have hkk : ⌈8 * (protoQ a b : ℝ) * (⌈4 * (protoQ a b : ℝ) / protoEta a b⌉₊ : ℝ) *
        max (fq (protoQ a b) ρ) (protoEta a b) / protoEta a b *
        Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * max (fq (protoQ a b) ρ) (protoEta a b) /
          protoEta a b)⌉₊ ≤ protoK a b := by
      apply Nat.ceil_mono
      have := kexpr_mono a b (max (fq (protoQ a b) ρ) (protoEta a b)) (protoC a b) hab
        (le_max_right _ _) hmax
      exact this
    have hq1 : 1 ≤ protoQ a b := by
      have : (1:ℝ) ≤ protoQ a b := by linarith
      exact_mod_cast this
    have h35 := corollary_3_5 hn hd hq1 ρ hρ (protoEta a b) hη hη1 (protoK a b) hkk
    have hsum : fq (protoQ a b) ρ + protoEta a b ≤ (a + b) / 2 := by
      unfold protoC at hfq; unfold protoEta at hη ⊢; linarith
    unfold protoPN
    by_cases hZ : zk ρ (protoK a b) ≤ 0
    · have : 0 ≤ ((a + b) / 2) ^ protoK a b := pow_nonneg (by linarith) _
      linarith
    · push_neg at hZ
      have hroot : (zk ρ (protoK a b) ^ ((1:ℝ) / protoK a b)) ^ protoK a b = zk ρ (protoK a b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le, one_div_mul_cancel, Real.rpow_one]
        exact_mod_cast (show protoK a b ≠ 0 by omega)
      rw [← hroot]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hZ.le _) (h35.trans hsum) _
