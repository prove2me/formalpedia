-- Prove2me | solution 1 for Young.Hybrid.deltaPrime_aux
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:02.439869+00:00
-- url     : https://prove2.me/submissions/89862594-8b0d-4da6-a26b-0f8410d40d03

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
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
import Mathlib

/-!
# The bootstrap of Section 2: Theorems 1.5 and 1.6 imply Theorem 1.1

`H1 e`: `Δ ≪ X^ε (Q²kT + N^e)` and `H2 e`: `Δ ≪ X^ε ((Q²kT)^e + N)`, with `X = QkTN`.
The trivial bound gives `H2 2` (`h2_two`).  Young's Proposition 2.6 (`h1_of_h2`) and
Proposition 2.5 (`h2_of_h1`) improve `e` to `2 - 1/e`, and `H1 e` for `e` close to `1` gives
Theorem 1.1 (`theorem11_of_h1`).  This file: the setup, Lemmas 2.3 and 2.4, and the two ends of
the chain.
-/

open Finset Real

namespace Young.Hybrid



















/-! ### The two ends of the chain -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- The shared part of Lemmas 2.3 and 2.4. -/
theorem solution {X' R' U' C' : ℝ} {ℓ : ℕ} {B M : ℝ} (hX : 1 ≤ X') (hR : 1 ≤ R')
    (hU : 1 ≤ U') (hC : 1 ≤ C') (hℓ : 1 ≤ ℓ) (hB : X' * R' ^ 2 * ℓ * U' ≤ B) (hM : 0 ≤ M) :
    R' * ℓ * U' * (M / C') ≤ B ^ 3 * M ∧ 1 ≤ R' ^ 2 * ℓ * U' ∧
      X' * (R' ^ 2 * ℓ * U') ≤ B ∧ X' * (M / C') = M * (X' / C') ∧ M / C' ≤ M := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hS : 1 ≤ R' ^ 2 * ℓ * U' := by
    have : 1 ≤ R' ^ 2 := one_le_pow₀ hR
    have := one_le_mul_of_one_le_of_one_le this hℓ'
    exact one_le_mul_of_one_le_of_one_le this hU
  have hXS : X' * (R' ^ 2 * ℓ * U') ≤ B := by
    have e : X' * (R' ^ 2 * ℓ * U') = X' * R' ^ 2 * ℓ * U' := by ring
    linarith
  have hSB : R' ^ 2 * ℓ * U' ≤ B := le_trans (le_mul_of_one_le_left (by linarith) hX) hXS
  have hR2 : R' ≤ R' ^ 2 := by nlinarith
  have hU1 : 1 ≤ (ℓ : ℝ) * U' := one_le_mul_of_one_le_of_one_le hℓ' hU
  have hRS : R' ^ 2 ≤ R' ^ 2 * ℓ * U' := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hU1
  have hRB : R' ≤ B := by linarith
  have hℓB : (ℓ : ℝ) ≤ B := by
    have : (ℓ : ℝ) ≤ ℓ * (R' ^ 2 * U') :=
      le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hU)
    have e : (ℓ : ℝ) * (R' ^ 2 * U') = R' ^ 2 * ℓ * U' := by ring
    linarith
  have hUB : U' ≤ B := by
    have : U' ≤ (R' ^ 2 * ℓ) * U' :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hℓ')
    linarith
  have hMC : M / C' ≤ M := div_le_self hM hC
  refine ⟨?_, hS, hXS, by ring, hMC⟩
  have h1 : R' * ℓ * U' ≤ B ^ 3 := by
    rw [show B ^ 3 = B * B * B by ring]
    exact mul_le_mul (mul_le_mul hRB hℓB (by linarith) (by linarith)) hUB (by linarith)
      (by nlinarith)
  exact mul_le_mul h1 hMC (div_nonneg hM (by linarith)) (pow_nonneg (by linarith) 3)
