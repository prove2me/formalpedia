-- Prove2me | solution 1 for Young.Hybrid.h1_of_h2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:50.78176+00:00
-- url     : https://prove2.me/submissions/f2c96ca3-f676-4dc9-a68b-e2c34e253948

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
import Theorems.hex_de.hex_62.Thm_Young_Hybrid_h1_caseI
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Theorems.hex_36.hex_59.Thm_Young_Hybrid_youngBound_push_Q
import Mathlib

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (η : ℝ) : (x ^ n) ^ η = (x ^ η) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]



/-- `(V^n)^η ≤ V` when `nη ≤ 1` and `V ≥ 1`. -/
theorem pow_rpow_le_self {V η : ℝ} (hV : 1 ≤ V) (hη : 0 ≤ η) {n : ℕ} (hn : n * η ≤ 1) :
    (V ^ n) ^ η ≤ V := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc V ^ ((n : ℝ) * η) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hn
    _ = V := Real.rpow_one V



/-- `x^{2 - 1/e} = x² / x^{1/e}`. -/
theorem rpow_two_sub {x e : ℝ} (hx : 0 < x) : x ^ (2 - 1 / e) = x ^ 2 / x ^ (1 / e) := by
  rw [Real.rpow_sub hx, Real.rpow_two]

/-! ### Proposition 2.6 -/



/-- `(x^a)^n = x^{n a}`. -/
theorem rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]



/-! ### Proposition 2.5 -/













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Young's Proposition 2.6**: Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`. -/
theorem solution (T16 : Theorem16' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    H1 Θ (2 - 1 / e) := by
  intro ε hε
  set ε1 := ε / 8 with hε1
  obtain ⟨CI, hCI0, hCI⟩ := h1_caseI T16 he1 he2 h ε1 (by positivity)
  set η := min (ε / 32) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη32 : 32 * η ≤ ε := by have := min_le_left (ε / 32) (1 / 4); linarith
  have hη4 : 4 * η ≤ 1 := by have := min_le_right (ε / 32) (1 / 4); linarith
  obtain ⟨K, C₀, hK, hC₀, hpush⟩ := youngBound_push_Q hη
  refine ⟨CI + C₀ * CI * K ^ ε1 * K ^ 2, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : 0 < e := by linarith
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have hNe1 : 1 ≤ N ^ (1 / e) := Real.one_le_rpow hN (by positivity)
  have hNe' : 0 ≤ N ^ (2 - 1 / e) := by positivity
  have hXε1 : X ^ ε1 ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  by_cases hc : N ^ 2 ≤ A * N ^ (1 / e)
  · refine youngBound_mono (hCI Q T N k hQ hk hT hN hc) ?_
    have : CI ≤ CI + C₀ * CI * K ^ ε1 * K ^ 2 := le_add_of_nonneg_right (by positivity)
    show CI * X ^ ε1 * A ≤ (CI + C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * (A + N ^ (2 - 1 / e))
    gcongr
    linarith
  push Not at hc
  have hAN : 0 < A * N ^ (1 / e) := by positivity
  set Y := √(N ^ 2 / (A * N ^ (1 / e))) with hYdef
  have hY2 : Y ^ 2 = N ^ 2 / (A * N ^ (1 / e)) := Real.sq_sqrt (by positivity)
  have hY1 : 1 ≤ Y := Real.one_le_sqrt.2 (by rw [le_div_iff₀ hAN]; linarith)
  have hYN : Y ≤ N := by
    rw [hYdef, Real.sqrt_le_left (by linarith)]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hA hNe1)
  have hYX : Y ≤ X ^ 4 := hYN.trans (hNX.trans (le_self_pow₀ hX1 (by norm_num)))
  set V4 := (X ^ 4) ^ η with hV4
  have hV40 : 0 ≤ V4 := by positivity
  have hV4X : V4 ≤ X := pow_rpow_le_self hX1 hη.le (by push_cast; linarith)
  set D := CI * (X * Y * (K * V4)) ^ ε1 * ((Q * Y * (K * V4)) ^ 2 * k * T) with hD
  have hD0 : 0 ≤ D := by positivity
  have hfin := hpush Q T N k hQ hk hT hN Y hY1 hYX D hD0 fun Q' h1 h2 ↦ by
    have hQ' : 1 ≤ Q' := le_trans hQ (le_trans (le_mul_of_one_le_right (by linarith) hY1) h1)
    have hc' : N ^ 2 ≤ Q' ^ 2 * k * T * N ^ (1 / e) := by
      have hQQ : (Q * Y) ^ 2 ≤ Q' ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have e1 : (Q * Y) ^ 2 * k * T * N ^ (1 / e) = N ^ 2 := by
        rw [mul_pow, hY2, hAdef]; field_simp
      calc N ^ 2 = (Q * Y) ^ 2 * k * T * N ^ (1 / e) := e1.symm
        _ ≤ Q' ^ 2 * k * T * N ^ (1 / e) := by gcongr
    refine youngBound_mono (hCI Q' T N k hQ' hk hT hN hc') ?_
    have hX' : Q' * k * T * N ≤ X * Y * (K * V4) := by
      calc Q' * k * T * N ≤ Q * Y * (K * V4) * k * T * N := by gcongr
        _ = X * Y * (K * V4) := by rw [hXdef]; ring
    rw [hD]
    gcongr
    all_goals first
      | exact Real.rpow_le_rpow (by positivity) hX' (by positivity)
      | exact le_trans (by positivity) h1
  refine youngBound_mono hfin ?_
  -- the arithmetic
  have hAY : A * Y ^ 2 = N ^ (2 - 1 / e) := by
    rw [hY2, rpow_two_sub (by linarith)]; field_simp
  have hbase : X * Y * (K * V4) ≤ K * X ^ 3 := by
    calc X * Y * (K * V4) ≤ X * X * (K * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hYN.trans hNX) (by linarith))
            (mul_le_mul_of_nonneg_left hV4X hK.le) (by positivity) (by positivity)
      _ = K * X ^ 3 := by ring
  have hpow1 : (X * Y * (K * V4)) ^ ε1 ≤ K ^ ε1 * X ^ (3 * ε1) := by
    calc (X * Y * (K * V4)) ^ ε1 ≤ (K * X ^ 3) ^ ε1 := Real.rpow_le_rpow (by positivity) hbase
          (by positivity)
      _ = K ^ ε1 * X ^ (3 * ε1) := by
          rw [Real.mul_rpow hK.le (by positivity), pow_rpow_comm' (by linarith), rpow_pow_eq
            (by linarith)]
          push_cast; ring_nf
  have hV42 : V4 ^ 2 = X ^ (8 * η) := by
    rw [hV4, pow_rpow_comm' (by linarith), rpow_pow_eq (by linarith), rpow_pow_eq (by linarith)]
    push_cast; ring_nf
  have hXexp : X ^ (3 * ε1) * X ^ (8 * η) ≤ X ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hε1]; linarith)
  have hDle : D ≤ CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e) := by
    have e1 : (Q * Y * (K * V4)) ^ 2 * k * T = K ^ 2 * V4 ^ 2 * (A * Y ^ 2) := by
      rw [hAdef]; ring
    rw [hD, e1, hAY, hV42]
    calc CI * (X * Y * (K * V4)) ^ ε1 * (K ^ 2 * X ^ (8 * η) * N ^ (2 - 1 / e))
        ≤ CI * (K ^ ε1 * X ^ (3 * ε1)) * (K ^ 2 * X ^ (8 * η) * N ^ (2 - 1 / e)) := by
          gcongr
      _ = CI * K ^ ε1 * K ^ 2 * (X ^ (3 * ε1) * X ^ (8 * η)) * N ^ (2 - 1 / e) := by ring
      _ ≤ CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e) := by gcongr
  calc C₀ * D ≤ C₀ * (CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e)) :=
        mul_le_mul_of_nonneg_left hDle hC₀.le
    _ = (C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * N ^ (2 - 1 / e) := by ring
    _ ≤ (CI + C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * (A + N ^ (2 - 1 / e)) := by
        gcongr
        · exact le_add_of_nonneg_left hCI0
        · linarith
