-- Prove2me | Definitions.hex_fd.hex_f2.Def_WSubmissionWeightedGlobalLightExtensionBackendSetupBudget
-- name    : WSubmissionWeightedGlobalLightExtensionBackendSetupBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:57:22.266269+00:00
-- url     : https://prove2.me/theorems/fdf29d87-6bd8-5bc1-a0aa-d1bd35c1e100
-- title:
--   W module Submission.Weighted.Global.LightExtensionBackendSetupBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_4a.hex_3a.Def_WSubmissionWeightedGlobalLightExtensionBackendSetup
import Definitions.hex_24.hex_e9.Def_WSubmissionThreeSumLightExtensionBackendBudget
import Definitions.hex_7c.hex_f4.Def_WSubmissionWeightedGlobalTernaryExtensionBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalExtensionBackendSetup
open LightExtensionBackendLayout TernaryExtensionEncoding WeightedGlobalSignedPadding WeightedGlobalCoverScale Filter Real
set_option maxHeartbeats 2000000

theorem time_polynomial (base d p q J : ℕ) :
    time base d p q J ≤ 20000000000*(d+p+q+J+2)^10 := by
  have ht := LightExtensionBackend.time_polynomial (factor base d p q J) q J
    (a base d q J) (b base d q J) (h base d q J) (r base d q J) (prod base d q J) (sum base d q J)
  have ht' : LightExtensionBackend.time (factor base d p q J) q J
      (a base d q J) (b base d q J) (h base d q J) (r base d q J) (prod base d q J) (sum base d q J)
      (LightIrreducibleFinder.uniformFactorTime d p q) ≤ 10000000000*(d+p+q+J+2)^10 := by
    simpa only [factor] using ht
  have h1 : 1 ≤ (d+p+q+J+2)^10 := Nat.one_le_pow _ _ (by omega)
  unfold time
  omega

theorem parameters_with_base (d p q J : ℕ) : d+p+q+J+2 ≤ (p+1)*(q+d+(J+2)+1) := by
  have hh : p ≤ p*(q+d+(J+2)+1) := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ p+(q+d+(J+2)+1) := by omega
    _ ≤ p*(q+d+(J+2)+1)+(q+d+(J+2)+1) := Nat.add_le_add_right hh _
    _ = _ := by ring

variable {p : ℕ} [Fact p.Prime]

/-- Fixed polynomial overhead of the fully concrete field backend is subpolynomial in n. -/
theorem parameter_polynomial_eventually {m b : ℕ} (hm : 0 < m) (hb : 1 < b)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) (D K : ℕ)
    (U : ℕ → ℕ) (hU : ∀ n, 1 < n → (U n : ℝ) ≤ (n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop,
      let J := paddedLength b (U n) (radixLength m n)
      let d := menuDegree p (J+2) K
      A*((d+p+p^d+J+2 : ℕ) : ℝ)^D ≤ (n : ℝ)^ε := by
  filter_upwards [WeightedGlobalExtensionBudget.extension_polynomial_budget (p := p) hm hb hκ hε
    (A*(p+1)^D) (by positivity) D K U hU] with n hn
  dsimp only
  let J := paddedLength b (U n) (radixLength m n)
  let d := menuDegree p (J+2) K
  have hp : (((d+p+p^d+J+2 : ℕ) : ℝ)) ≤ (p+1)*((p^d+d+(J+2)+1 : ℕ) : ℝ) := by
    exact_mod_cast parameters_with_base d p (p^d) J
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp D) hA
  calc
    _ ≤ A*((p+1)*((p^d+d+(J+2)+1 : ℕ) : ℝ))^D := hpow
    _ = A*(p+1)^D*(((p^d+d+(J+2)+1 : ℕ) : ℝ))^D := by rw [mul_pow]; ring
    _ ≤ _ := hn

theorem time_eventually {m b : ℕ} (hm : 0 < m) (hb : 1 < b)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (K : ℕ) (U base : ℕ → ℕ)
    (hU : ∀ n, 1 < n → (U n : ℝ) ≤ (n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop,
      let J := paddedLength b (U n) (radixLength m n)
      let d := menuDegree p (J+2) K
      (time (base n) d p (p^d) J : ℝ) ≤ (n : ℝ)^ε := by
  filter_upwards [parameter_polynomial_eventually (p := p) hm hb hκ hε
    20000000000 (by norm_num) 10 K U hU] with n hn
  dsimp only
  let J := paddedLength b (U n) (radixLength m n)
  let d := menuDegree p (J+2) K
  have htR : (time (base n) d p (p^d) J : ℝ) ≤
      20000000000*((d+p+p^d+J+2 : ℕ) : ℝ)^10 := by
    exact_mod_cast time_polynomial (base n) d p (p^d) J
  exact htR.trans hn

theorem reserve_eventually {m b : ℕ} (hm : 0 < m) (hb : 1 < b)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (K : ℕ) (U : ℕ → ℕ)
    (hU : ∀ n, 1 < n → (U n : ℝ) ≤ (n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop,
      let J := paddedLength b (U n) (radixLength m n)
      let d := menuDegree p (J+2) K
      (reserve d p (p^d) J : ℝ) ≤ (n : ℝ)^ε := by
  filter_upwards [parameter_polynomial_eventually (p := p) hm hb hκ hε
    100000000 (by norm_num) 6 K U hU] with n hn
  simpa only [reserve,params,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hn

end ThreeSum.LightWeightedGlobalExtensionBackendSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


