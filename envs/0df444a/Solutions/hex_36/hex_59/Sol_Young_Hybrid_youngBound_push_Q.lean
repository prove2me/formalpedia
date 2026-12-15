-- Prove2me | solution 1 for Young.Hybrid.youngBound_push_Q
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:52:47.146461+00:00
-- url     : https://prove2.me/submissions/a9d53baa-4869-46c4-ae6b-529720174fbb

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_95.hex_2f.Thm_Young_Hybrid_choose_P
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_3d.hex_e8.Thm_Young_Hybrid_youngBound_iterate_Q
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# Pushing `Q` or `N` up by a given factor

For `η > 0` there are constants such that, for `X = QkTN` and `1 ≤ Y ≤ X`,
`Δ(Q, k, T, N) ≪_η sup Δ(Q', k, T, N)` over `Q' ∈ [QY, QY · K X^η]`
(`youngBound_push_Q`), and likewise for `N` (`youngBound_push_N`).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Pushing `Q` up** by a factor `Y ≤ X⁴`, `X = QkTN`, at the cost of a constant and of a
window of size `K (X⁴)^η`. -/
theorem solution {η : ℝ} (hη : 0 < η) : ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → ∀ Y : ℝ, 1 ≤ Y →
      Y ≤ (Q * k * T * N) ^ 4 → ∀ D : ℝ, 0 ≤ D →
        (∀ Q', Q * Y ≤ Q' → Q' ≤ Q * Y * (K * ((Q * k * T * N) ^ 4) ^ η) → YoungBound Θ Q' k T N D) →
          YoungBound Θ Q k T N (C₀ * D) := by
  obtain ⟨P0, hP0, M0, hch⟩ := choose_P hη
  refine ⟨8 ^ M0 * P0, 4 ^ M0, by positivity, by positivity, ?_⟩
  intro Q T N k hQ hk hT hN Y hY hYX D hD h
  obtain ⟨hX1, hQX, hkX, -, hNX⟩ := le_prod_facts hQ hk hT hN
  have hX4 : Q * k * T * N ≤ (Q * k * T * N) ^ 4 := le_self_pow₀ hX1 (by norm_num)
  have hQX := hQX.trans hX4
  have hkX := hkX.trans hX4
  have hNX := hNX.trans hX4
  have hX1 : 1 ≤ (Q * k * T * N) ^ 4 := one_le_pow₀ hX1
  set X := (Q * k * T * N) ^ 4
  obtain ⟨m, hmM, hYP, hPY, hcard⟩ := hch X Y hX1 hY hYX
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX1 hη.le
  set P := P0 * X ^ η
  have hP : 2 ^ 20 ≤ P := by nlinarith
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
  refine youngBound_mono (youngBound_iterate_Q hk hT hN hP hD m Q hQ ?_ fun Q' h1 h2 ↦ h Q' ?_ ?_)
    (mul_le_mul_of_nonneg_right h4 hD)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have a1 : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
    have a2 : Real.log k ≤ Real.log X := Real.log_le_log (by linarith) hkX
    have a3 : Real.log (Q * (8 * P) ^ m) ≤ Real.log (X * (8 * P) ^ m) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hQX (by positivity))
    linarith
  · exact le_trans (mul_le_mul_of_nonneg_left hYP (by linarith)) h1
  · refine h2.trans ?_
    rw [mul_pow]
    have h8 : (8 : ℝ) ^ m ≤ 8 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
    have : (8 : ℝ) ^ m * P ^ m ≤ 8 ^ M0 * (Y * P) :=
      mul_le_mul h8 hPY (by positivity) (by positivity)
    calc Q * (8 ^ m * P ^ m) ≤ Q * (8 ^ M0 * (Y * P)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = Q * Y * (8 ^ M0 * P0 * X ^ η) := by ring
