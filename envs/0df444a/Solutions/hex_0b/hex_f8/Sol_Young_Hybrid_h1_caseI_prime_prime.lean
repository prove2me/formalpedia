-- Prove2me | solution 1 for Young.Hybrid.h1_caseI_prime_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:45.261301+00:00
-- url     : https://prove2.me/submissions/eb73dc3f-a1b3-4a74-97de-9ba0806c7ada

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_c1.hex_04.Def_Young_Hybrid_Thm16Final
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_af.hex_46.Thm_Young_Hybrid_deltaPrimeBound_mono
import Theorems.hex_4f.hex_f6.Thm_Young_Hybrid_deltaPrime_of_h2
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_cf.hex_d8.Thm_Young_Hybrid_pow_rpow_comm_prime
import Theorems.hex_02.hex_9f.Thm_Young_Hybrid_pow_rpow_le_self
import Theorems.hex_2a.hex_12.Thm_Young_Hybrid_rpow_inv_rpow_prime
import Theorems.hex_40.hex_83.Thm_Young_Hybrid_rpow_le_sq_of_le
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

















/-! ### Theorem 1.6 -/



/-! ### The bootstrap with `Theorem16''` -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- The main case of Proposition 2.6 (`h1_caseI`) from `Theorem16''`. -/
theorem solution (T16 : Theorem16'' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      N ^ 2 ≤ Q ^ 2 * k * T * N ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T)) := by
  intro ε hε
  set η := min (ε / 27) (1 / 30) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη27 : 27 * η ≤ ε := by have := min_le_left (ε / 27) (1 / 30); linarith
  have hη30 : 30 * η ≤ 1 := by have := min_le_right (ε / 27) (1 / 30); linarith
  obtain ⟨C16, hC16, hT16⟩ := T16 η hη
  obtain ⟨C2, hC2, hDP⟩ := deltaPrime_of_h2 he1 h hη
  refine ⟨C16 * (1 + 2 * C2), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hNe : N ^ (1 / e) ≤ N := by
    calc N ^ (1 / e) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by rw [div_le_one he0]; exact he1)
      _ = N := Real.rpow_one N
  have hNA : N ≤ A := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ N by linarith) (1 / e)]
  -- the hypothesis of Theorem 1.6
  have hcond : N ≤ A := hNA
  set Qs := N / (k * Q * T) with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  obtain ⟨W, hW⟩ : ∃ W, W = V := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hQsA : Qs ^ 2 * k * T = N ^ 2 / A := by
    rw [hQs, hAdef]; field_simp
  have hWV : W ≤ V ^ 3 := by rw [hW]; exact le_self_pow₀ hV1 (by norm_num)
  set B := Qs ^ 2 * k * T * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hBeq : B = N ^ 2 / A * W ^ 3 := by rw [hB, hQsA]
  set Dw := C2 * (B ^ 3 * (N * W)) ^ η * (B ^ e + N * W) with hDw
  -- the window bound
  have hbar : DeltaPrimeWin W Qs k T N Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Qs * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Qs * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC2)
      (add_le_add (Real.rpow_le_rpow hRk0 hRk (by linarith)) hM2) (by positivity)
      (by positivity)
  have hY := hT16 Q T N k hQ hk hT hN hcond Dw (by positivity) (by rw [hW] at hbar; exact hbar)
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hN2A : N ^ 2 / A ≤ N ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm A (N ^ (1 / e))]
  have hBe : B ^ e ≤ N * V ^ 18 := by
    rw [hBeq, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (N ^ 2 / A) ^ e ≤ N := by
      calc (N ^ 2 / A) ^ e ≤ (N ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hN2A (by linarith)
        _ = N := rpow_inv_rpow_prime (by linarith) he0
    have h2 : (W ^ 3) ^ e ≤ (V ^ 9) ^ 2 :=
      rpow_le_sq_of_le (by positivity) (by
        calc W ^ 3 ≤ (V ^ 3) ^ 3 := pow_le_pow_left₀ hW0 hWV 3
          _ = V ^ 9 := by ring) (one_le_pow₀ hV1) (by linarith) he2
    calc (N ^ 2 / A) ^ e * (W ^ 3) ^ e ≤ N * (V ^ 9) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = N * V ^ 18 := by ring
  have hBle : B ≤ N ^ 2 * V ^ 9 := by
    rw [hBeq]
    have h1 : N ^ 2 / A ≤ N ^ 2 := div_le_self (by positivity) hA
    calc N ^ 2 / A * W ^ 3 ≤ N ^ 2 * (V ^ 3) ^ 3 :=
          mul_le_mul h1 (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
      _ = N ^ 2 * V ^ 9 := by ring
  have hpowη : (B ^ 3 * (N * W)) ^ η ≤ V ^ 8 := by
    have h1 : B ^ 3 * (N * W) ≤ X ^ 7 * V ^ 30 := by
      calc B ^ 3 * (N * W) ≤ (N ^ 2 * V ^ 9) ^ 3 * (N * V ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hBle 3) (mul_le_mul_of_nonneg_left hWV
              (by linarith)) (by positivity) (by positivity)
        _ = N ^ 7 * V ^ 30 := by ring
        _ ≤ X ^ 7 * V ^ 30 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hNX 7) (by positivity)
    calc (B ^ 3 * (N * W)) ^ η ≤ (X ^ 7 * V ^ 30) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 7) ^ η * (V ^ 30) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 7 * (V ^ 30) ^ η := by rw [pow_rpow_comm_prime (by linarith)]
      _ ≤ V ^ 7 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 8 := by ring
  have hNW : N * W ≤ N * V ^ 18 := by
    refine mul_le_mul_of_nonneg_left (hWV.trans ?_) (by linarith)
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hDw : A / N * Dw ≤ 2 * C2 * V ^ 26 * A := by
    have hAN : 0 ≤ A / N := by positivity
    have h1 : A / N * (B ^ e + N * W) ≤ 2 * A * V ^ 18 := by
      have := add_le_add hBe hNW
      calc A / N * (B ^ e + N * W) ≤ A / N * (N * V ^ 18 + N * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hAN
        _ = 2 * A * V ^ 18 := by field_simp; ring
    calc A / N * Dw = C2 * (B ^ 3 * (N * W)) ^ η * (A / N * (B ^ e + N * W)) := by
          rw [hDw]; ring
      _ ≤ C2 * V ^ 8 * (2 * A * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC2) h1 (by positivity) (by positivity)
      _ = 2 * C2 * V ^ 26 * A := by ring
  have hV27 : V ^ 27 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have hV26 : V * V ^ 26 = V ^ 27 := by ring
  calc C16 * X ^ η * (A + A / N * Dw) ≤ C16 * V * (A + 2 * C2 * V ^ 26 * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C16 * V * (V ^ 26 * A + 2 * C2 * V ^ 26 * A) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C16 * (1 + 2 * C2) * V ^ 27 * A := by ring
    _ ≤ C16 * (1 + 2 * C2) * X ^ ε * A := by gcongr
