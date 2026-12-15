-- Prove2me | Definitions.hex_17.hex_60.Def_NCTBatch032
-- name    : NCTBatch032
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:06:31.258828+00:00
-- url     : https://prove2.me/theorems/1760595c-1ecc-54c3-ade8-9798eae0966b
-- title:
--   Error budgets for adaptive question reduction
-- statement:
--   The bounds track how errors accumulate in a stage, under iteration and under changes of scale. They supply explicit budgets for the adaptive steps used to shorten the questions of a verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/RestrictedErrorBounds.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.ErrorBounds, MIPRE.Foundations.Introspection.AdaptiveStageBudget, MIPRE.Foundations.Introspection.AdaptiveIterationBudget, MIPRE.Foundations.Introspection.AdaptivePowerBudget.

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.Introspection.ErrorBounds -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







section

/-! # Normalizing the final introspection error

The paper's final soundness estimate absorbs any fixed concave power and
constant multiple into `a * (x^a * ε^b + x^(-b))`. The coefficient and the new
exponent are explicit here, including the normalization `a ≥ 1`, `0 < b ≤ 1`.
No induction estimate is assumed or encoded by the definitions in this file.
-/

noncomputable section

namespace MIPRE.Introspection

/-- The two terms of the introspection soundness loss, with `x = λ n`. -/
def errorProfile (a b x ε : ℝ) : ℝ := a * (x ^ a * ε ^ b + x ^ (-b))

theorem errorProfile_nonneg {a b x ε : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    0 ≤ errorProfile a b x ε := by unfold errorProfile; positivity

/-- The coefficient prescribed by the paper, enlarged also to be at least one. -/
def powerCoefficient (C a r : ℝ) : ℝ := max 1 (max (C * a ^ r) (a * r))

theorem one_le_powerCoefficient (C a r : ℝ) : 1 ≤ powerCoefficient C a r := le_max_left _ _

theorem mul_rpow_le_powerCoefficient (C a r : ℝ) : C * a ^ r ≤ powerCoefficient C a r :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mul_le_powerCoefficient (C a r : ℝ) : a * r ≤ powerCoefficient C a r :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- A fixed concave power of the original soundness profile has the required final shape. -/
theorem errorProfile_power {C a b r x ε : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    C * (errorProfile a b x ε) ^ r ≤
      errorProfile (powerCoefficient C a r) (b * r) x ε := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1).trans hx
  have hu : 0 ≤ x ^ a * ε ^ b := mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hε _)
  have hv : 0 ≤ x ^ (-b) := Real.rpow_nonneg hx0 _
  have hcoeff : 0 ≤ C * a ^ r := mul_nonneg hC (Real.rpow_nonneg ha _)
  calc
    C * (errorProfile a b x ε) ^ r =
        (C * a ^ r) * (x ^ a * ε ^ b + x ^ (-b)) ^ r := by
      rw [errorProfile, Real.mul_rpow ha (add_nonneg hu hv)]
      ring
    _ ≤ (C * a ^ r) * ((x ^ a * ε ^ b) ^ r + (x ^ (-b)) ^ r) :=
      mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hu hv hr0 hr1) hcoeff
    _ = (C * a ^ r) * (x ^ (a * r) * ε ^ (b * r) + x ^ (-(b * r))) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hε _),
        ← Real.rpow_mul hx0, ← Real.rpow_mul hε, ← Real.rpow_mul hx0, neg_mul]
    _ ≤ powerCoefficient C a r *
        (x ^ (powerCoefficient C a r) * ε ^ (b * r) + x ^ (-(b * r))) := by
      apply mul_le_mul (mul_rpow_le_powerCoefficient C a r)
      · exact add_le_add
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx (mul_le_powerCoefficient C a r))
            (Real.rpow_nonneg hε _)) le_rfl
      · positivity
      · exact (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_powerCoefficient C a r)
    _ = errorProfile (powerCoefficient C a r) (b * r) x ε := rfl

/-- The new exponent is positive and at most one whenever the input exponent and power are. -/
theorem power_exponent_bounds {b r : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < b * r ∧ b * r ≤ 1 := by
  refine ⟨mul_pos hb0 hr0, ?_⟩
  calc b * r ≤ 1 * r := mul_le_mul_of_nonneg_right hb1 hr0.le
    _ ≤ 1 := by simpa using hr1

/-- Final error absorption, with all constants independent of `x` and `ε`. -/
theorem exists_errorProfile_power {C a b r : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ a' b' : ℝ, 1 ≤ a' ∧ 0 < b' ∧ b' ≤ 1 ∧
      ∀ x ε : ℝ, 1 ≤ x → 0 ≤ ε →
        C * (errorProfile a b x ε) ^ r ≤ errorProfile a' b' x ε := by
  refine ⟨powerCoefficient C a r, b * r, one_le_powerCoefficient C a r,
    (power_exponent_bounds hb0 hb1 hr0 hr1).1,
    (power_exponent_bounds hb0 hb1 hr0 hr1).2, ?_⟩
  intro x ε hx hε
  exact errorProfile_power hC ha hr0.le hr1 hx hε

/-- The exponent after `k` square roots. -/
def rootExponent (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem rootExponent_pos (k : ℕ) : 0 < rootExponent k := pow_pos (by norm_num) k

theorem rootExponent_le_one (k : ℕ) : rootExponent k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Applying the square root a fixed finite number of times. -/
def iteratedRoot : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => Real.sqrt (iteratedRoot k t)

theorem iteratedRoot_eq_rpow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedRoot k t = t ^ rootExponent k := by
  induction k with
  | zero => simp [iteratedRoot, rootExponent]
  | succ k ih =>
    rw [iteratedRoot, ih, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
    simp only [rootExponent, pow_succ]

/-- Every fixed stack of square roots is absorbed with explicit exponent `b / 2^k`. -/
theorem errorProfile_iteratedRoot {C a b x ε : ℝ} (k : ℕ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    C * iteratedRoot k (errorProfile a b x ε) ≤
      errorProfile (powerCoefficient C a (rootExponent k)) (b * rootExponent k) x ε := by
  rw [iteratedRoot_eq_rpow k (errorProfile_nonneg ha (by linarith) hε)]
  exact errorProfile_power hC ha (rootExponent_pos k).le (rootExponent_le_one k) hx hε

/-- A previously proved loss bound can be inserted into the fixed power estimate. -/
theorem errorProfile_power_of_le {C a b r x ε δ : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 1 ≤ x) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ errorProfile a b x ε) :
    C * δ ^ r ≤ errorProfile (powerCoefficient C a r) (b * r) x ε := by
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδ hr0) hC).trans
    (errorProfile_power hC ha hr0 hr1 hx hε)

/-- Scaling the test error, as happens in detyping, changes only a fixed coefficient. -/
theorem errorProfile_scale_input {a b c x ε : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    errorProfile a b x (c * ε) ≤ max 1 (c ^ b) * errorProfile a b x ε := by
  have hu : 0 ≤ x ^ a * ε ^ b := mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hε _)
  have hv : 0 ≤ x ^ (-b) := Real.rpow_nonneg hx _
  have hfirst := mul_le_mul_of_nonneg_right (le_max_right 1 (c ^ b)) hu
  have hsecond := mul_le_mul_of_nonneg_right (le_max_left 1 (c ^ b)) hv
  unfold errorProfile
  rw [Real.mul_rpow hc hε]
  calc
    a * (x ^ a * (c ^ b * ε ^ b) + x ^ (-b)) ≤
        a * (max 1 (c ^ b) * (x ^ a * ε ^ b) + max 1 (c ^ b) * x ^ (-b)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      nlinarith only [hfirst, hsecond]
    _ = max 1 (c ^ b) * (a * (x ^ a * ε ^ b + x ^ (-b))) := by ring

/-- Constant rescaling of the input error followed by a concave power is absorbed too. -/
theorem errorProfile_scaled_power {C a b c r x ε : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    C * (errorProfile a b x (c * ε)) ^ r ≤
      errorProfile (powerCoefficient (C * (max 1 (c ^ b)) ^ r) a r) (b * r) x ε := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1).trans hx
  have hscale := Real.rpow_le_rpow (errorProfile_nonneg (b := b) ha hx0 (mul_nonneg hc hε))
    (errorProfile_scale_input (b := b) ha hc hx0 hε) hr0
  have hk : 0 ≤ max 1 (c ^ b) := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  rw [Real.mul_rpow hk (errorProfile_nonneg ha hx0 hε)] at hscale
  have h := mul_le_mul_of_nonneg_left hscale hC
  rw [← mul_assoc] at h
  exact h.trans (errorProfile_power (mul_nonneg hC (Real.rpow_nonneg hk _))
    ha hr0 hr1 hx hε)

/-- The state replacement cost used at the end of soundness remains a square-root loss. -/
theorem state_transfer_loss_le_three_sqrt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ + 2 * Real.sqrt δ ≤ 3 * Real.sqrt δ := by
  have hs := Real.sq_sqrt hδ0
  have hroot := Real.sqrt_nonneg δ
  have hroot1 : Real.sqrt δ ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (Real.sqrt δ - 1)]

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AdaptiveStageBudget -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # One common quantitative budget for the adaptive stage

The three actual-test estimates share one budget. The malformed-answer
contribution is included in the marginal constant. The replacement loss
has three square roots, and the same recurrence can be used at every level.
-/

namespace MIPRE.Introspection

/-- `e` is ordered-edge count times game failure; `z` and `h` are the
primitive Z and fixed hiding errors. `r` is the remaining CL depth. -/
def adaptiveStageBudget (r : ℕ) (e z h : ℝ) : ℝ :=
  64 * z + (512 * (r : ℝ) ^ 2 + 224) * e + 64 * h

theorem adaptiveStageBudget_nonneg (r : ℕ) {e z h : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    0 ≤ adaptiveStageBudget r e z h := by
  unfold adaptiveStageBudget
  positivity

theorem marginal_le_adaptiveStageBudget (r : ℕ) {e z h : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    16 * z + 56 * e ≤ adaptiveStageBudget r e z h := by
  unfold adaptiveStageBudget
  nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) he]

theorem Z_le_adaptiveStageBudget (r : ℕ) {e z h : ℝ}
    (he : 0 ≤ e) (hh : 0 ≤ h) :
    64 * z + 224 * e ≤ adaptiveStageBudget r e z h := by
  unfold adaptiveStageBudget
  nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) he]

theorem X_le_adaptiveStageBudget (r : ℕ) {e z h : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ z) :
    16 * ((32 * (r : ℝ) ^ 2 + 6) * e + 4 * h) ≤
      adaptiveStageBudget r e z h := by
  unfold adaptiveStageBudget
  nlinarith

/-- The exact game-value loss from mixing, common-ancilla dilation, and
projective measurement replacement. -/
noncomputable def adaptiveStepLoss (δ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * Real.sqrt (56 * Real.sqrt δ))

theorem adaptiveStepLoss_nonneg (δ : ℝ) : 0 ≤ adaptiveStepLoss δ := by
  unfold adaptiveStepLoss
  positivity

theorem adaptiveStepLoss_mono {δ η : ℝ} (h : δ ≤ η) :
    adaptiveStepLoss δ ≤ adaptiveStepLoss η := by
  unfold adaptiveStepLoss
  gcongr

/-- One replacement costs at most eight times the third iterated square
root of the common stage budget, with a universal coefficient. -/
theorem adaptiveStepLoss_le_root (δ : ℝ) :
    adaptiveStepLoss δ ≤ 8 * iteratedRoot 3 δ := by
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have h₁ : Real.sqrt (56 * Real.sqrt δ) ≤ 8 * Real.sqrt (Real.sqrt δ) := by
    calc
      _ ≤ Real.sqrt (64 * Real.sqrt δ) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sqrt_nonneg δ]
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), h64]
  unfold adaptiveStepLoss
  calc
    _ ≤ 2 * Real.sqrt (16 * Real.sqrt (Real.sqrt δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      linarith
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16]
      simp only [iteratedRoot]
      ring

/-- An explicit failure recurrence with fixed primitive errors. It records
the loss from each replacement; constructing the strategies is separate. -/
noncomputable def adaptiveFailureBudget (r : ℕ) (edges z h initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => let e := adaptiveFailureBudget r edges z h initial n
      e + adaptiveStepLoss (adaptiveStageBudget r (edges * e) z h)

theorem adaptiveFailureBudget_step (r n : ℕ) (edges z h initial : ℝ) :
    adaptiveFailureBudget r edges z h initial (n + 1) =
      adaptiveFailureBudget r edges z h initial n +
        adaptiveStepLoss (adaptiveStageBudget r
          (edges * adaptiveFailureBudget r edges z h initial n) z h) := rfl

theorem adaptiveFailureBudget_mono (r : ℕ) (edges z h initial : ℝ) :
    Monotone (adaptiveFailureBudget r edges z h initial) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [adaptiveFailureBudget_step]
  exact le_add_of_nonneg_right (adaptiveStepLoss_nonneg _)

end MIPRE.Introspection

end

/- MIPRE.Foundations.Introspection.AdaptiveIterationBudget -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A positive small-error threshold for every adaptive stage

The failure recurrence has an explicit inverse threshold. For any fixed
depth and number of replacements, sufficiently small initial and primitive
errors keep every common stage budget at most one. The construction uses
the proved triple-square-root replacement loss; no stage-smallness premise
is built into the threshold.
-/

noncomputable section
namespace MIPRE.Introspection

theorem adaptiveStageBudget_mono_depth {r s : ℕ} (hrs : r ≤ s)
    {e z h : ℝ} (he : 0 ≤ e) :
    adaptiveStageBudget r e z h ≤ adaptiveStageBudget s e z h := by
  have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hsquare : (r : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
    nlinarith [(show (0 : ℝ) ≤ r from Nat.cast_nonneg r),
      (show (0 : ℝ) ≤ s from Nat.cast_nonneg s)]
  have hc : (512 * (r : ℝ) ^ 2 + 224) * e ≤
      (512 * (s : ℝ) ^ 2 + 224) * e :=
    mul_le_mul_of_nonneg_right (by linarith) he
  unfold adaptiveStageBudget
  linarith

theorem adaptiveStageBudget_mono_errors (r : ℕ)
    {e e' z z' h h' : ℝ} (he : e ≤ e') (hz : z ≤ z') (hh : h ≤ h') :
    adaptiveStageBudget r e z h ≤ adaptiveStageBudget r e' z' h' := by
  unfold adaptiveStageBudget
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hz (by norm_num))
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem adaptiveFailureBudget_nonneg (r n : ℕ) (edges z h : ℝ)
    {initial : ℝ} (hi : 0 ≤ initial) :
    0 ≤ adaptiveFailureBudget r edges z h initial n := by
  exact hi.trans (adaptiveFailureBudget_mono r edges z h initial (Nat.zero_le n))

/-- A coefficient controlling the whole stage when its three error inputs
are all at most the same number. -/
def adaptiveBudgetCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  (512 * (r : ℝ) ^ 2 + 224) * edges + 128

theorem adaptiveBudgetCoefficient_pos (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    0 < adaptiveBudgetCoefficient r edges := by
  unfold adaptiveBudgetCoefficient
  positivity

theorem adaptiveStageBudget_le_coefficient (r : ℕ) {edges f z h t : ℝ}
    (hE : 0 ≤ edges) (hf : f ≤ t) (hz : z ≤ t) (hh : h ≤ t) :
    adaptiveStageBudget r (edges * f) z h ≤ adaptiveBudgetCoefficient r edges * t := by
  calc
    _ ≤ adaptiveStageBudget r (edges * t) t t :=
      adaptiveStageBudget_mono_errors r (mul_le_mul_of_nonneg_left hf hE) hz hh
    _ = _ := by unfold adaptiveStageBudget adaptiveBudgetCoefficient; ring

/-- A stack of three square roots exactly inverts the eighth power on
nonnegative inputs. -/
theorem iteratedRoot_three_pow_eight {t : ℝ} (ht : 0 ≤ t) :
    iteratedRoot 3 (t ^ 8) = t := by
  have h8 : t ^ 8 = (t ^ 4) ^ 2 := by ring
  have h4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  simp only [iteratedRoot]
  rw [h8, Real.sqrt_sq (by positivity : 0 ≤ t ^ 4), h4,
    Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht]

/-- Explicit inverse thresholds. The half-size term controls the old
failure and the eighth-power term controls the new replacement loss. -/
def adaptiveSmallThreshold (r : ℕ) (edges : ℝ) : ℕ → ℝ
  | 0 => 1 / adaptiveBudgetCoefficient r edges
  | n + 1 => min (adaptiveSmallThreshold r edges n / 2)
      ((adaptiveSmallThreshold r edges n / 16) ^ 8 / adaptiveBudgetCoefficient r edges)

theorem adaptiveSmallThreshold_pos (r n : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    0 < adaptiveSmallThreshold r edges n := by
  have hC := adaptiveBudgetCoefficient_pos r hE
  induction n with
  | zero => exact div_pos (by norm_num) hC
  | succ n ih =>
    exact lt_min (div_pos ih (by norm_num))
      (div_pos (pow_pos (div_pos ih (by norm_num)) _) hC)

theorem adaptiveSmallThreshold_antitone (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    Antitone (adaptiveSmallThreshold r edges) := by
  apply antitone_nat_of_succ_le
  intro n
  calc
    adaptiveSmallThreshold r edges (n + 1) ≤ adaptiveSmallThreshold r edges n / 2 :=
      min_le_left _ _
    _ ≤ adaptiveSmallThreshold r edges n := by
      linarith [adaptiveSmallThreshold_pos r n hE]

/-- One actual numerical recurrence step consumes exactly one inverse
threshold level. In particular, this is derived from the replacement loss
formula, rather than requiring the desired next bound as a hypothesis. -/
theorem adaptiveFailure_step_le_threshold (r n : ℕ) {edges f z h : ℝ}
    (hE : 0 ≤ edges)
    (hf : f ≤ adaptiveSmallThreshold r edges (n + 1))
    (hz : z ≤ adaptiveSmallThreshold r edges (n + 1))
    (hh : h ≤ adaptiveSmallThreshold r edges (n + 1)) :
    f + adaptiveStepLoss (adaptiveStageBudget r (edges * f) z h) ≤
      adaptiveSmallThreshold r edges n := by
  have hC := adaptiveBudgetCoefficient_pos r hE
  have ht := (adaptiveSmallThreshold_pos r n hE).le
  have hs₁ : adaptiveSmallThreshold r edges (n + 1) ≤
      adaptiveSmallThreshold r edges n / 2 := min_le_left _ _
  have hs₂ : adaptiveSmallThreshold r edges (n + 1) ≤
      (adaptiveSmallThreshold r edges n / 16) ^ 8 / adaptiveBudgetCoefficient r edges :=
    min_le_right _ _
  have hb : adaptiveStageBudget r (edges * f) z h ≤
      (adaptiveSmallThreshold r edges n / 16) ^ 8 := by
    refine (adaptiveStageBudget_le_coefficient r hE hf hz hh).trans ?_
    have hs := (le_div_iff₀ hC).mp hs₂
    simpa only [mul_comm] using hs
  have hl := (adaptiveStepLoss_mono hb).trans
    (adaptiveStepLoss_le_root ((adaptiveSmallThreshold r edges n / 16) ^ 8))
  rw [iteratedRoot_three_pow_eight (div_nonneg ht (by norm_num))] at hl
  linarith

/-- If all three initial errors fit the depth-N threshold, the failure
after n replacements fits the threshold with N-n levels remaining. -/
theorem adaptiveFailureBudget_le_threshold (r N : ℕ) {edges z h initial : ℝ}
    (hE : 0 ≤ edges) (hi : initial ≤ adaptiveSmallThreshold r edges N)
    (hz : z ≤ adaptiveSmallThreshold r edges N)
    (hh : h ≤ adaptiveSmallThreshold r edges N) :
    ∀ n, n ≤ N → adaptiveFailureBudget r edges z h initial n ≤
      adaptiveSmallThreshold r edges (N - n) := by
  intro n
  induction n with
  | zero => intro _; simpa only [adaptiveFailureBudget, Nat.sub_zero] using hi
  | succ n ih =>
    intro hn
    have hn' : n ≤ N := (Nat.le_succ n).trans hn
    have hsub : N - n = (N - (n + 1)) + 1 := by omega
    have hlevel : (N - (n + 1)) + 1 ≤ N := by omega
    have ht := adaptiveSmallThreshold_antitone r hE hlevel
    have hf : adaptiveFailureBudget r edges z h initial n ≤
        adaptiveSmallThreshold r edges ((N - (n + 1)) + 1) := by
      simpa only [hsub] using ih hn'
    rw [adaptiveFailureBudget_step]
    exact adaptiveFailure_step_le_threshold r (N - (n + 1)) hE hf
      (hz.trans ht) (hh.trans ht)

/-- An explicit sufficient condition for every stage budget required by a
finite adaptive iteration, including the final numerical bound. -/
theorem adaptiveStageBudget_le_one_of_threshold (r N : ℕ) {edges z h initial : ℝ}
    (hE : 0 ≤ edges) (hi : initial ≤ adaptiveSmallThreshold r edges N)
    (hz : z ≤ adaptiveSmallThreshold r edges N)
    (hh : h ≤ adaptiveSmallThreshold r edges N)
    (n : ℕ) (hn : n ≤ N) :
    adaptiveStageBudget r (edges * adaptiveFailureBudget r edges z h initial n) z h ≤ 1 := by
  have hC := adaptiveBudgetCoefficient_pos r hE
  have ht₀ := adaptiveSmallThreshold_antitone r hE (Nat.zero_le N)
  have htn := adaptiveSmallThreshold_antitone r hE (Nat.zero_le (N - n))
  have hf := (adaptiveFailureBudget_le_threshold r N hE hi hz hh n hn).trans htn
  calc
    _ ≤ adaptiveBudgetCoefficient r edges * adaptiveSmallThreshold r edges 0 :=
      adaptiveStageBudget_le_coefficient r hE hf (hz.trans ht₀) (hh.trans ht₀)
    _ = 1 := by simp [adaptiveSmallThreshold, ne_of_gt hC]

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptivePowerBudget -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Power bounds for the full finite adaptive recurrence

Each replacement introduces three square roots. For any fixed number of
replacements the actual failure recurrence is bounded by an explicit
constant times the corresponding iterated root of a common primitive
error. A second explicit coefficient makes this bound at least one outside
the proved admissible small-error regime. These numerical statements do not
assume the existence or soundness of the strategy construction.
-/

noncomputable section
namespace MIPRE.Introspection

theorem iteratedRoot_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ iteratedRoot n t := by
  cases n with
  | zero => exact ht
  | succ n => exact Real.sqrt_nonneg _

theorem iteratedRoot_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < iteratedRoot n t := by
  induction n with
  | zero => exact ht
  | succ n ih => exact Real.sqrt_pos.mpr ih

theorem iteratedRoot_mono (n : ℕ) : Monotone (iteratedRoot n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => Real.sqrt_le_sqrt (ih h)

theorem iteratedRoot_one (n : ℕ) : iteratedRoot n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iteratedRoot, ih, Real.sqrt_one]

theorem iteratedRoot_le_one (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    iteratedRoot n t ≤ 1 := by
  simpa only [iteratedRoot_one] using iteratedRoot_mono n ht

theorem iteratedRoot_add (m n : ℕ) (t : ℝ) :
    iteratedRoot (m + n) t = iteratedRoot m (iteratedRoot n t) := by
  induction m with
  | zero => simp only [Nat.zero_add, iteratedRoot]
  | succ m ih => simp only [Nat.succ_add, iteratedRoot, ih]

theorem self_le_iteratedRoot (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ iteratedRoot n t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ih.trans (Real.le_sqrt_self_iff.mpr (iteratedRoot_le_one n ht1))

theorem sqrt_scale_le {c t : ℝ} (hc : 1 ≤ c) :
    Real.sqrt (c * t) ≤ c * Real.sqrt t := by
  rw [Real.sqrt_mul (by linarith : 0 ≤ c)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_self_iff.mpr (Or.inr hc)) (Real.sqrt_nonneg t)

/-- A coefficient at least one can be kept unchanged through any fixed
stack of square roots, which is convenient for explicit uniform constants. -/
theorem iteratedRoot_scale_le (n : ℕ) {c t : ℝ} (hc : 1 ≤ c) :
    iteratedRoot n (c * t) ≤ c * iteratedRoot n t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (Real.sqrt_le_sqrt ih).trans (sqrt_scale_le hc)

theorem adaptiveBudgetCoefficient_one_le (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ adaptiveBudgetCoefficient r edges := by
  have hm : 0 ≤ (512 * (r : ℝ) ^ 2 + 224) * edges := by positivity
  unfold adaptiveBudgetCoefficient
  linarith

/-- The coefficient accumulated per replacement in a simple power bound. -/
def adaptivePowerCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  1 + 8 * adaptiveBudgetCoefficient r edges

theorem adaptivePowerCoefficient_one_le (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ adaptivePowerCoefficient r edges := by
  unfold adaptivePowerCoefficient
  linarith [adaptiveBudgetCoefficient_pos r hE]

/-- The actual finite recurrence has exponent `8^(-n)`. This estimate has
no stage-admissibility premise and works for any fixed number of steps,
including two full local iterations. -/
theorem adaptiveFailureBudget_le_power (r n : ℕ) {edges z h initial t : ℝ}
    (hE : 0 ≤ edges) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hi : initial ≤ t) (hz : z ≤ t) (hh : h ≤ t) :
    adaptiveFailureBudget r edges z h initial n ≤
      adaptivePowerCoefficient r edges ^ n * iteratedRoot (3 * n) t := by
  have hC := adaptiveBudgetCoefficient_one_le r hE
  have hK := adaptivePowerCoefficient_one_le r hE
  induction n with
  | zero => simpa only [adaptiveFailureBudget, pow_zero, Nat.mul_zero,
      iteratedRoot, one_mul] using hi
  | succ n ih =>
    have hKn : 1 ≤ adaptivePowerCoefficient r edges ^ n := one_le_pow₀ hK
    have hKn0 : 0 ≤ adaptivePowerCoefficient r edges ^ n := by linarith
    have hRn0 := iteratedRoot_nonneg (3 * n) ht0
    have hRn1 := iteratedRoot_le_one (3 * n) ht1
    have htR : t ≤ adaptivePowerCoefficient r edges ^ n * iteratedRoot (3 * n) t := by
      calc
        t ≤ iteratedRoot (3 * n) t := self_le_iteratedRoot _ ht0 ht1
        _ ≤ adaptivePowerCoefficient r edges ^ n * iteratedRoot (3 * n) t := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hKn) hRn0]
    have hb := adaptiveStageBudget_le_coefficient r hE ih (hz.trans htR) (hh.trans htR)
    have hCK : 1 ≤ adaptiveBudgetCoefficient r edges * adaptivePowerCoefficient r edges ^ n := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ adaptiveBudgetCoefficient r edges * adaptivePowerCoefficient r edges ^ n :=
          mul_le_mul hC hKn (by norm_num) (by linarith)
    have hs := iteratedRoot_scale_le 3
      (t := iteratedRoot (3 * n) t) hCK
    have hl := (adaptiveStepLoss_mono hb).trans
      (adaptiveStepLoss_le_root
        (adaptiveBudgetCoefficient r edges *
          (adaptivePowerCoefficient r edges ^ n * iteratedRoot (3 * n) t)))
    have hl' : adaptiveStepLoss (adaptiveStageBudget r
        (edges * adaptiveFailureBudget r edges z h initial n) z h) ≤
        8 * (adaptiveBudgetCoefficient r edges * adaptivePowerCoefficient r edges ^ n) *
          iteratedRoot 3 (iteratedRoot (3 * n) t) := by
      apply hl.trans
      have hmul := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8)
      simpa only [mul_assoc] using hmul
    have hpre := ih.trans (mul_le_mul_of_nonneg_left
      (self_le_iteratedRoot 3 hRn0 hRn1) hKn0)
    have he : iteratedRoot (3 * (n + 1)) t = iteratedRoot 3 (iteratedRoot (3 * n) t) := by
      rw [show 3 * (n + 1) = 3 + 3 * n by omega, iteratedRoot_add]
    rw [adaptiveFailureBudget_step]
    calc
      _ ≤ adaptivePowerCoefficient r edges ^ n * iteratedRoot 3 (iteratedRoot (3 * n) t) +
          8 * (adaptiveBudgetCoefficient r edges * adaptivePowerCoefficient r edges ^ n) *
            iteratedRoot 3 (iteratedRoot (3 * n) t) := add_le_add hpre hl'
      _ = _ := by rw [he, pow_succ]; unfold adaptivePowerCoefficient; ring

theorem adaptiveSmallThreshold_le_one (r n : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    adaptiveSmallThreshold r edges n ≤ 1 := by
  have hC := adaptiveBudgetCoefficient_pos r hE
  calc
    _ ≤ adaptiveSmallThreshold r edges 0 :=
      adaptiveSmallThreshold_antitone r hE (Nat.zero_le n)
    _ ≤ 1 := by
      change 1 / adaptiveBudgetCoefficient r edges ≤ 1
      exact (div_le_iff₀ hC).mpr (by simpa only [one_mul] using
        adaptiveBudgetCoefficient_one_le r hE)

/-- This fixed coefficient also pays for the trivial probability bound
outside the admissible regime. The denominator is strictly positive. -/
def adaptiveSoundnessCoefficient (r : ℕ) (edges : ℝ) (n : ℕ) : ℝ :=
  max (adaptivePowerCoefficient r edges ^ n)
    (1 / iteratedRoot (3 * n) (adaptiveSmallThreshold r edges n))

theorem adaptiveSoundnessCoefficient_one_le (r n : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ adaptiveSoundnessCoefficient r edges n :=
  (one_le_pow₀ (adaptivePowerCoefficient_one_le r hE)).trans (le_max_left _ _)

theorem adaptiveFailureBudget_le_soundness_power (r n : ℕ)
    {edges z h initial t : ℝ} (hE : 0 ≤ edges) (ht0 : 0 ≤ t)
    (ht : t ≤ adaptiveSmallThreshold r edges n)
    (hi : initial ≤ t) (hz : z ≤ t) (hh : h ≤ t) :
    adaptiveFailureBudget r edges z h initial n ≤
      adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) t := by
  exact (adaptiveFailureBudget_le_power r n hE ht0
    (ht.trans (adaptiveSmallThreshold_le_one r n hE)) hi hz hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (iteratedRoot_nonneg _ ht0))

/-- If the common input error exceeds the explicit admissible threshold,
the same soundness power bound is at least one. -/
theorem one_le_soundness_power_of_threshold_le (r n : ℕ) {edges t : ℝ}
    (hE : 0 ≤ edges) (ht : adaptiveSmallThreshold r edges n ≤ t) :
    1 ≤ adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) t := by
  have hroot := iteratedRoot_pos (3 * n) (adaptiveSmallThreshold_pos r n hE)
  have hrootle := iteratedRoot_mono (3 * n) ht
  have hroot0 : 0 ≤ iteratedRoot (3 * n) t := hroot.le.trans hrootle
  calc
    (1 : ℝ) = (1 / iteratedRoot (3 * n) (adaptiveSmallThreshold r edges n)) *
        iteratedRoot (3 * n) (adaptiveSmallThreshold r edges n) := by
      simp [ne_of_gt hroot]
    _ ≤ (1 / iteratedRoot (3 * n) (adaptiveSmallThreshold r edges n)) *
        iteratedRoot (3 * n) t :=
      mul_le_mul_of_nonneg_left hrootle (by positivity)
    _ ≤ adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) t :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hroot0

/-- The full numerical dichotomy for any finite number of replacements:
either the original admissibility threshold holds and the actual recurrence
is bounded, or the very same power bound makes probability loss vacuous. -/
theorem adaptiveSoundness_power_cases (r n : ℕ) {edges z h initial t : ℝ}
    (hE : 0 ≤ edges) (ht0 : 0 ≤ t)
    (hi : initial ≤ t) (hz : z ≤ t) (hh : h ≤ t) :
    (t ≤ adaptiveSmallThreshold r edges n ∧
      adaptiveFailureBudget r edges z h initial n ≤
        adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) t) ∨
      1 ≤ adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) t := by
  by_cases ht : t ≤ adaptiveSmallThreshold r edges n
  · exact Or.inl ⟨ht, adaptiveFailureBudget_le_soundness_power r n hE ht0 ht hi hz hh⟩
  · exact Or.inr (one_le_soundness_power_of_threshold_le r n hE (le_of_not_ge ht))

/-- The uniform power controlling both numerical regimes has exactly the
paper's required two-term profile after fixed-power absorption. -/
theorem adaptiveSoundness_power_le_errorProfile (r n : ℕ)
    {edges a b x ε : ℝ} (hE : 0 ≤ edges) (ha : 0 ≤ a)
    (hx : 1 ≤ x) (hε : 0 ≤ ε) :
    adaptiveSoundnessCoefficient r edges n * iteratedRoot (3 * n) (errorProfile a b x ε) ≤
      errorProfile (powerCoefficient (adaptiveSoundnessCoefficient r edges n) a
        (rootExponent (3 * n))) (b * rootExponent (3 * n)) x ε :=
  errorProfile_iteratedRoot (3 * n)
    (by linarith [adaptiveSoundnessCoefficient_one_le r n hE]) ha hx hε

/-- Constants for the final soundness profile depend only on fixed depth,
edge count, number of replacements, and the primitive profile constants. -/
theorem exists_adaptiveSoundness_errorProfile (r n : ℕ) {edges a b : ℝ}
    (hE : 0 ≤ edges) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ a' b' : ℝ, 1 ≤ a' ∧ 0 < b' ∧ b' ≤ 1 ∧
      ∀ x ε : ℝ, 1 ≤ x → 0 ≤ ε →
        adaptiveSoundnessCoefficient r edges n *
          iteratedRoot (3 * n) (errorProfile a b x ε) ≤ errorProfile a' b' x ε := by
  refine ⟨powerCoefficient (adaptiveSoundnessCoefficient r edges n) a (rootExponent (3 * n)),
    b * rootExponent (3 * n), one_le_powerCoefficient _ _ _,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).1,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).2, ?_⟩
  intro x ε hx hε
  exact adaptiveSoundness_power_le_errorProfile r n hE ha hx hε

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.RestrictedErrorBounds -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Absorbing restriction loss into the introspection error profile

Restriction multiplies the QLD failure by a fixed edge count. The finite-game
argument also needs a budget for the original failure. These lemmas absorb both
changes into constants independent of the verifier index and strategy error.
-/

noncomputable section
namespace MIPRE.Introspection

/-- On the unit interval, the normalized error profile dominates the original
failure, even after increasing that failure by a fixed restriction factor. -/
theorem self_le_errorProfile_scaled {a b c x ε : ℝ}
    (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc : 1 ≤ c)
    (hx : 1 ≤ x) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ≤ errorProfile a b x (c * ε) := by
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hεc : ε ≤ c * ε := by nlinarith
  have hp := (Real.self_le_rpow_of_le_one hε0 hε1 hb1).trans
    (Real.rpow_le_rpow hε0 hεc hb0)
  have hxa := Real.one_le_rpow hx ha0
  have hn := Real.rpow_nonneg (mul_nonneg hc0 hε0) b
  have hterm : ε ≤ x ^ a * (c * ε) ^ b :=
    hp.trans (by nlinarith)
  have htail := Real.rpow_nonneg hx0 (-b)
  unfold errorProfile
  nlinarith

/-- The normalized profile is already at least one above the unit interval. -/
theorem one_le_errorProfile {a b x ε : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hx : 1 ≤ x) (hε : 1 ≤ ε) : 1 ≤ errorProfile a b x ε := by
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxpow := Real.one_le_rpow hx ha0
  have hεpow := Real.one_le_rpow hε hb
  have htail := Real.rpow_nonneg hx0 (-b)
  have hprod : 1 ≤ x ^ a * ε ^ b := by nlinarith
  unfold errorProfile
  nlinarith

/-- A fixed restriction factor and the original-failure budget can both be
absorbed into the two-term profile. The large-error case uses only `v ≥ 0`. -/
theorem errorProfile_of_restricted_bound {C a b c x ε δ v : ℝ} (k : ℕ)
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hc : 1 ≤ c) (hx : 1 ≤ x) (hε : 0 ≤ ε)
    (hδ : δ ≤ errorProfile a b x (c * ε)) (hv : 0 ≤ v)
    (hvalue : 1 - C * iteratedRoot k (max ε δ) ≤ v) :
    1 - errorProfile
      (powerCoefficient (C * (max 1 (c ^ b)) ^ rootExponent k) a (rootExponent k))
      (b * rootExponent k) x ε ≤ v := by
  by_cases hε1 : ε ≤ 1
  · have hmax : max ε δ ≤ errorProfile a b x (c * ε) := max_le
      (self_le_errorProfile_scaled ha hb0.le hb1 hc hx hε hε1) hδ
    have hp0 := errorProfile_nonneg (a := a) (b := b) (x := x)
      (ε := c * ε) (by linarith) (by linarith) (mul_nonneg (by linarith) hε)
    have hroot := mul_le_mul_of_nonneg_left (iteratedRoot_mono k hmax) hC
    rw [iteratedRoot_eq_rpow k hp0] at hroot
    have hfinal := hroot.trans (errorProfile_scaled_power hC (by linarith)
      (by linarith) (rootExponent_pos k).le (rootExponent_le_one k) hx hε)
    linarith
  · have hlarge := one_le_errorProfile
      (one_le_powerCoefficient (C * (max 1 (c ^ b)) ^ rootExponent k) a (rootExponent k))
      (mul_pos hb0 (rootExponent_pos k)).le hx (le_of_not_ge hε1)
    linarith

end MIPRE.Introspection
end

end


