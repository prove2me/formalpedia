-- Prove2me | solution 1 for Young.Hybrid.div_totient_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:43.662349+00:00
-- url     : https://prove2.me/submissions/81c6a9e2-8da6-4047-bbe4-c492f6b1715e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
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
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ca.hex_8c.Thm_Young_Hybrid_div_totient_eq_prod
import Theorems.hex_c9.hex_5a.Thm_Young_Hybrid_norm_natCast_sub_one
import Theorems.hex_9e.hex_33.Thm_Young_Hybrid_prod_inv_one_sub_rpow_le
import Mathlib

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- `n/φ(n) ≪_ε n^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n ≠ 0 → (n : ℝ) / (n.totient : ℝ) ≤ K * (n : ℝ) ^ ε := by
  obtain ⟨K, hK, hKb⟩ := prod_inv_one_sub_rpow_le hε
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have h := congrArg norm (div_totient_eq_prod hn)
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_prod] at h
  rw [h]
  refine le_trans (prod_le_prod (fun p _ ↦ norm_nonneg _) fun p hp ↦ ?_) (hKb n hn)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  rw [norm_div, Complex.norm_natCast, norm_natCast_sub_one hp']
  have h1 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h3 : (p : ℝ) ^ (-1 : ℝ) = 1 / p := by rw [Real.rpow_neg_one, one_div]
  rw [h3] at h1
  rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
  have : 1 / (p : ℝ) * p = 1 := by field_simp
  nlinarith
