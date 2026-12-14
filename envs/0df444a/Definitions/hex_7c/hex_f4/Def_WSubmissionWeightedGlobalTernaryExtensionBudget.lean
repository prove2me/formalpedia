-- Prove2me | Definitions.hex_7c.hex_f4.Def_WSubmissionWeightedGlobalTernaryExtensionBudget
-- name    : WSubmissionWeightedGlobalTernaryExtensionBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:45:33.383943+00:00
-- url     : https://prove2.me/theorems/7cf4e055-1028-5208-bf54-531b5291d281
-- title:
--   W module Submission.Weighted.Global.TernaryExtensionBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_24.hex_34.Def_WSubmissionThreeSumTernaryExtensionCandidates
import Definitions.hex_e7.hex_af.Def_WSubmissionWeightedGlobalTernarySignedPreparationBudget
import Definitions.hex_c2.hex_5d.Def_WSubmissionThreeSumTernaryExtensionEncoding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalExtensionBudget
open ThreeSum.TernaryExtensionEncoding
open Filter Real WeightedGlobalSignedPadding WeightedGlobalCoverScale
open WeightedGlobalSignedPreparationBudget
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000

theorem degree_le_field_size (d : ℕ) : d≤p^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have hp := (Fact.out : p.Prime).one_lt
    have hpos := pow_pos (Fact.out : p.Prime).pos d
    nlinarith

theorem menu_parameters_bound (J K : ℕ) :
    p^(menuDegree p (J+2) K)+menuDegree p (J+2) K+(J+2)+1≤
      (48*p^(4*K+1)+3)*(J+1) := by
  have hq := menu_field_upper (p := p) (J+2) K
  have hd := degree_le_field_size (p := p) (menuDegree p (J+2) K)
  have hmul : 8*p^(4*K+1)*(J+2+1)≤24*p^(4*K+1)*(J+1) := by
    have hh := Nat.mul_le_mul_left (8*p^(4*K+1)) (show J+2+1≤3*(J+1) by omega)
    nlinarith
  nlinarith

/-- Every fixed polynomial cost of constructing the field, its complete
multiplication table, and every seed row is absorbed into any positive power
of the original input length. The field size is the actual ceiling-log size. -/
theorem extension_polynomial_budget {m b : ℕ} (hm : 0<m) (hb : 1<b)
    {κ ε : ℝ} (hκ : 0≤κ) (hε : 0<ε) (A : ℝ) (hA : 0≤A) (D K : ℕ)
    (U : ℕ→ℕ) (hU : ∀ n, 1<n → (U n : ℝ)≤(n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop,
      let J := paddedLength b (U n) (radixLength m n)
      A*((p^(menuDegree p (J+2) K)+menuDegree p (J+2) K+(J+2)+1 : ℕ) : ℝ)^D≤
        (n : ℝ)^ε := by
  let C : ℝ := (48*p^(4*K+1)+3 : ℕ)
  have hC : 0≤C := by dsimp [C]; positivity
  filter_upwards [polynomial_digit_budget hm hb hκ hε (A*C^D) (by positivity) D U hU] with n hn
  dsimp only
  let J := paddedLength b (U n) (radixLength m n)
  have hparams : ((p^(menuDegree p (J+2) K)+menuDegree p (J+2) K+(J+2)+1 : ℕ) : ℝ)≤
      C*((J : ℝ)+1) := by
    dsimp [C]
    exact_mod_cast menu_parameters_bound (p := p) J K
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hparams D) hA
  have hlog : (1 : ℝ)≤((Nat.log 2 (3*U n+1) : ℝ)+2)^D :=
    one_le_pow₀ (by have h : (0 : ℝ)≤(Nat.log 2 (3*U n+1) : ℝ) := Nat.cast_nonneg _; linarith)
  calc
    _ ≤ A*(C*((J : ℝ)+1))^D := hp
    _ = A*C^D*((J : ℝ)+1)^D := by rw [mul_pow]; ring
    _ ≤ A*C^D*((J : ℝ)+1)^D*((Nat.log 2 (3*U n+1) : ℝ)+2)^D :=
      le_mul_of_one_le_right (by positivity) hlog
    _ ≤ _ := hn

end ThreeSum.WeightedGlobalExtensionBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


