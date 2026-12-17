-- Prove2me | solution 1 for Young.Hybrid.sum_r_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:07.341732+00:00
-- url     : https://prove2.me/submissions/34d5320b-9990-4a75-94ec-1b4fe4cd2aa2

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
import Theorems.hex_5f.hex_e4.Thm_Young_Hybrid_card_smooth_le_rpow
import Theorems.hex_9a.hex_e8.Thm_Young_Hybrid_clog_add_one_le
import Theorems.hex_30.hex_e3.Thm_Young_Hybrid_div_totient_le_rpow
import Theorems.hex_27.hex_aa.Thm_Young_Hybrid_one_le_of_mem_moduliW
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

open scoped Classical in
/-- **The `r`-sum**: `Σ_{r ≤ Y, r k-smooth} (rk/φ(rk)) (⌈log₂ ⌊Y/r⌋⌉ + 1) ≪_ε (Yk)^{3ε}`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q Y : ℝ) (k : ℕ), 1 ≤ k → 1 ≤ Y →
      ∑ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) ≤
        K * (Y * k) ^ (3 * ε) := by
  classical
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := clog_add_one_le hε
  obtain ⟨K₃, hK₃, h₃⟩ := card_smooth_le_rpow hε
  refine ⟨K₁ * K₂ * K₃, by positivity, fun Q Y k hk hY ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hYk : 1 ≤ Y * k := by nlinarith
  set F := ((Icc 1 ⌊Y⌋₊).filter fun n ↦ n.primeFactors ⊆ k.primeFactors)
  have hpt : ∀ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
      ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) ≤
      if r ∈ F then K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε) else 0 := by
    intro r hr
    have hr1 := one_le_of_mem_moduliW hr
    split_ifs with h hF hF
    · have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hrk : ((r * k : ℕ) : ℝ) ≤ Y * k := by
        push_cast; exact mul_le_mul_of_nonneg_right h.1 (by linarith)
      have a1 := h₁ (r * k) (by positivity)
      have a2 : ((r * k : ℕ) : ℝ) ^ ε ≤ (Y * k) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hrk hε.le
      have hM : 1 ≤ ⌊Y / r⌋₊ := Nat.le_floor (by
        rw [Nat.cast_one, le_div_iff₀ (by linarith)]; linarith [h.1])
      have a3 := h₂ _ hM
      have a4 : (⌊Y / r⌋₊ : ℝ) ^ ε ≤ Y ^ ε := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans ?_)
          hε.le
        exact div_le_self (by linarith) hr1'
      calc ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ)
          ≤ (K₁ * (Y * k) ^ ε) * (K₂ * Y ^ ε) := by
            refine mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left a2 (by linarith)))
              (a3.trans (mul_le_mul_of_nonneg_left a4 (by linarith))) (Nat.cast_nonneg _)
              (by positivity)
        _ = _ := rfl
    · exfalso; apply hF
      rw [mem_filter, mem_Icc]
      refine ⟨⟨hr1, Nat.le_floor h.1⟩, fun p hp ↦ ?_⟩
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.2 ⟨hp', h.2 p hp' (Nat.dvd_of_mem_primeFactors hp), by omega⟩
    · positivity
    · rfl
  refine (sum_le_sum hpt).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcard : ((moduliW Q).filter (· ∈ F)).card ≤ F.card := card_le_card (by
    intro r hr; exact (mem_filter.1 hr).2)
  have hc := h₃ k Y (by omega) hY
  have hYe : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε.le
  have hke : 1 ≤ (k : ℝ) ^ ε := Real.one_le_rpow hk1 hε.le
  have e1 : (Y * k) ^ (3 * ε) = (Y * k) ^ ε * (Y * k) ^ ε * (Y * k) ^ ε := by
    rw [show 3 * ε = ε + ε + ε by ring, Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
  have e2 : (Y * k) ^ ε = Y ^ ε * (k : ℝ) ^ ε := Real.mul_rpow (by linarith) (by linarith)
  have hYYk : Y ^ ε ≤ (Y * k) ^ ε := by rw [e2]; nlinarith
  calc (((moduliW Q).filter (· ∈ F)).card : ℝ) * (K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε))
      ≤ (K₃ * Y ^ ε * (k : ℝ) ^ ε) * (K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε)) := by
        gcongr
        exact (Nat.cast_le.2 hcard).trans hc
    _ = K₁ * K₂ * K₃ * ((Y ^ ε * (k : ℝ) ^ ε) * (Y * k) ^ ε * Y ^ ε) := by ring
    _ ≤ K₁ * K₂ * K₃ * ((Y * k) ^ ε * (Y * k) ^ ε * (Y * k) ^ ε) := by
        rw [← e2]; gcongr
    _ = _ := by rw [e1]
