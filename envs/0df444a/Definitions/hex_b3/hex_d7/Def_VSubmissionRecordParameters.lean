-- Prove2me | Definitions.hex_b3.hex_d7.Def_VSubmissionRecordParameters
-- name    : VSubmissionRecordParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:15:39.894873+00:00
-- url     : https://prove2.me/theorems/b3d7e323-9720-5021-935e-9fca8f577e5b
-- title:
--   Van der Waerden module Submission.Record.Parameters
-- statement:
--   Module `Submission.Record.Parameters` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Definitions.hex_b3.hex_70.Def_VSubmissionOAICombinatoricsProgressionColoringGenericAsymptotics
import Definitions.hex_27.hex_46.Def_VSubmissionOAICombinatoricsProgressionColoringParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open Filter Topology

/-- The explicit `short-period-runs-proof.md` tuple, checked over ℚ. -/
theorem oneNinth_scalar_margins :
    let a : ℚ := 1677721599 / 3355443200
    let m : ℚ := 3355443199 / 3355443200
    let b : ℚ := 2047999997 / 4096000000
    let ε : ℚ := 1 / 3355443200
    let εreg : ℚ := 1 / 3355443200
    let δ : ℚ := 1 / 3355443200
    let δs : ℚ := 1 / 2
    let γ : ℚ := 2047999987 / 4096000000
    let c : ℚ := 4194303967198445607 / 33554432000000000000
    0 < a ∧ 0 < b ∧ 0 < c ∧ 2 * a < m ∧ m < 1 ∧ b < a ∧ a + b < 1 ∧
    0 < ε ∧ ε < 1 / 2 ∧ 0 < εreg ∧ εreg ≤ 1 / 2 ∧
    0 < δ ∧ δ < 1 ∧ 0 < δs ∧ δs < 1 ∧
    γ < (1 / 2 - ε) * (1 - εreg) * (1 - δ) ∧ 2 * c < γ * b ∧
    γ * b / 2 - c = 1 / 1000000000000 := by
  norm_num

/-- Split the flip budget using the *same* normalized digit rank in the
certificate and progression counts. The two classes have identical slack. -/
theorem rank_split_margin (b γ c κ : ℚ) (hb : 0 < b) (hc : 0 < c)
    (hmargin : 2 * c < γ * b) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) :
    let ν := 2 - κ
    let μ := (γ * b - 2 * c) / 2
    let θ := (κ * c + γ * b - ν * c) / (2 * b)
    0 < μ ∧ 0 < θ ∧ θ < γ ∧ b * θ - κ * c = μ ∧ b * (γ - θ) - ν * c = μ := by
  dsimp
  have hb2 : 0 < 2 * b := by linarith
  have hcκ := mul_nonneg hκ hc.le
  have hν : 0 ≤ (2 - κ) * c := mul_nonneg (by linarith) hc.le
  have hκc := mul_le_mul_of_nonneg_right hκ' hc.le
  have hθ : b * ((κ * c + γ * b - (2 - κ) * c) / (2 * b)) =
      (κ * c + γ * b - (2 - κ) * c) / 2 := by
    field_simp [hb.ne']
  refine ⟨by linarith, (div_pos ?_ hb2), (div_lt_iff₀ hb2).2 ?_, ?_, ?_⟩ <;>
    nlinarith only [hcκ, hν, hκc, hmargin, hθ]

/-- Scale used for the low-light run descriptors in the short-period
argument: both the return cutoff and the number of heavy labels are at most
`D * ceil(log k)^2`, with `D = ceil(k^(49/100))`. -/
noncomputable def shortRunCodeScale (k : ℕ) : ℕ :=
  ⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ * ⌈Real.log k⌉₊ ^ 2

/-- Once `log k ≥ 1`, the two logarithmic ceiling factors in the short-run
cutoff are at least one, so the cutoff dominates its dimension scale. -/
theorem shortRunCodeScale_ge_dimension (k : ℕ) (hlog : 1 ≤ Real.log k) :
    (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤ shortRunCodeScale k := by
  have hkpow : 0 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by positivity
  have hceilPow : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤
      (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceilLog : (1 : ℝ) ≤ (⌈Real.log k⌉₊ : ℝ) :=
    le_trans hlog (Nat.le_ceil _)
  unfold shortRunCodeScale
  push_cast
  have hlogsq : (1 : ℝ) ≤ (⌈Real.log k⌉₊ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((⌈Real.log k⌉₊ : ℝ) - 1)]
  calc
    (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤
        (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) := hceilPow
    _ = (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) * 1 := by ring
    _ ≤ (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) *
        (⌈Real.log k⌉₊ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogsq (by positivity)

/-- An explicit polynomial bound for twice the pinned outer cutoff. -/
theorem eventually_twice_source_cutoff_le_pow4 : ∀ᶠ k : ℕ in atTop,
    ∀ _hk : 3 ≤ k,
      0 < 2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k ∧
      2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k ≤ k ^ 4 := by
  have hcut := Scaling.eventually_rpow_le
    (C := 4) (eps := 1) (by norm_num : (1 / 2 : ℝ) < 4)
    (by norm_num) (by norm_num)
  filter_upwards [hcut] with k hcut
  intro _hk
  have hk1 : 1 ≤ k := le_trans (by norm_num : 1 ≤ 3) _hk
  have hcutoff := _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff_upper hk1
  have hboundReal :
      ((2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k : ℕ) : ℝ) ≤
        (k : ℝ) ^ 4 := by
    calc
      _ ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        push_cast
        nlinarith [hcutoff]
      _ ≤ (k : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast]
        convert hcut using 1
        norm_num
  have hbound : 2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k ≤ k ^ 4 := by
    exact_mod_cast hboundReal
  exact ⟨Nat.mul_pos (by norm_num) (_root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff_pos hk1), hbound⟩

/-- The actual short-period parameter `D ceil(log k)^2` from the source. -/
noncomputable def sourceShortPeriodCutoff (k : ℕ) : ℕ :=
  _root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k * ⌈Real.log k⌉₊ ^ 2

/-- The baseline construction's actual dimension and short-period cutoff meet
both coarse hypotheses used in the third-family margin, eventually. -/
theorem eventually_source_short_period_parameters : ∀ᶠ k : ℕ in atTop,
    ∀ _hlargeK : 3 ≤ k,
      0 < sourceShortPeriodCutoff k ∧
      sourceShortPeriodCutoff k ≤ k ^ 4 ∧
      (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k : ℝ) ≤
        2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
  have hpower := Scaling.eventually_rpow_le
    (by norm_num : (1 / 10 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hpower, hlog] with k hpower hlog
  intro _hlargeK
  have hk1Nat : 1 ≤ k := le_trans (by norm_num : 1 ≤ 3) _hlargeK
  have hlog' : 1 ≤ Real.log (k : ℝ) := by simpa using hlog
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Nat
  have hdimReal := _root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension_upper hk1Nat
  have hpower' : 2 * (k : ℝ) ^ (1 / 10 : ℝ) ≤ (k : ℝ) := by
    simpa using hpower
  have hdimNat : _root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k ≤ k := by
    exact_mod_cast (le_trans hdimReal hpower')
  have hlogceil : ⌈Real.log (k : ℝ)⌉₊ ≤ k := by
    have hlogpos : 0 ≤ Real.log (k : ℝ) := by linarith [hlog']
    have hceil := Nat.ceil_lt_add_one hlogpos
    have hlogle : Real.log (k : ℝ) + 1 ≤ k := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
      linarith
    exact_mod_cast (show (⌈Real.log (k : ℝ)⌉₊ : ℝ) ≤ k by linarith)
  have hlogsq : ⌈Real.log (k : ℝ)⌉₊ ^ 2 ≤ k ^ 2 :=
    Nat.pow_le_pow_left hlogceil 2
  have hcutoff_le : sourceShortPeriodCutoff k ≤ k ^ 3 := by
    unfold sourceShortPeriodCutoff
    calc
      _ ≤ k * k ^ 2 := Nat.mul_le_mul hdimNat hlogsq
      _ = k ^ 3 := by
        rw [Nat.mul_comm k (k ^ 2)]
        exact (pow_succ k 2).symm
  have hk3k4 : k ^ 3 ≤ k ^ 4 := by
    calc
      k ^ 3 = k ^ 3 * 1 := by simp
      _ ≤ k ^ 3 * k := Nat.mul_le_mul_left _ (by omega : 1 ≤ k)
      _ = k ^ 4 := (pow_succ k 3).symm
  have hlogceilpos : 0 < ⌈Real.log (k : ℝ)⌉₊ := by
    have h : (1 : ℝ) ≤ (⌈Real.log (k : ℝ)⌉₊ : ℝ) :=
      le_trans hlog' (Nat.le_ceil _)
    exact_mod_cast (show (0 : ℝ) < (⌈Real.log (k : ℝ)⌉₊ : ℝ) by linarith)
  have hcutoffpos : 0 < sourceShortPeriodCutoff k := by
    unfold sourceShortPeriodCutoff
    exact Nat.mul_pos (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension_pos
      hk1Nat) (pow_pos hlogceilpos 2)
  have hpowmon : (k : ℝ) ^ (1 / 10 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hdim49 : (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    calc
      _ ≤ 2 * (k : ℝ) ^ (1 / 10 : ℝ) := hdimReal
      _ ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowmon (by norm_num)
  exact ⟨hcutoffpos, le_trans hcutoff_le hk3k4, hdim49⟩

/-- For the source's short-event parameters `ε = 1/200`, `δₛ = 1/2`
and `Mₛ = shortRunCodeScale k`, the two scalar hypotheses of the third-family
local-lemma reduction hold eventually. The remaining hypothesis is the
geometric incidence estimate. -/
theorem eventually_oneNinth_third_family_scalar_margins : ∀ᶠ k : ℕ in atTop,
    1 + Real.log 2 ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000 ∧
    8 * (k : ℝ) * Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) ≤ 1 := by
  have hlarge := Scaling.eventually_le_nat_rpow
    (by norm_num : (0 : ℝ) < 1677721599 / 3355443200)
    (22517998136852480000 * (1 + Real.log 2))
  have hdecay := Scaling.tendsto_rpow_mul_exp_neg_rpow
    (a := 1) (b := 1 / 45035996273704960000) (t := 1677721599 / 3355443200)
    (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * Real.exp (-(1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) < 1 / 8 := by
    simpa only [Real.rpow_one] using
      hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hlog : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k := by
    have htend := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop))
    exact htend.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlarge, hsmall, hlog, eventually_ge_atTop (1 : ℕ)]
    with k hlarge hsmall hlog hk
  have hscale : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤ shortRunCodeScale k :=
    shortRunCodeScale_ge_dimension k hlog
  constructor
  · exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 22517998136852480000)).2
      (by nlinarith [hlarge, hscale])
  · have hexp : Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) ≤
        Real.exp (-(1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hscale]
    exact le_of_lt (calc
      8 * (k : ℝ) * Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000)
          ≤ 8 * (k : ℝ) * Real.exp (-(1 / 45035996273704960000 : ℝ) *
              (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) := by
            gcongr
      _ < 1 := by nlinarith [hsmall])

/-- Once the coordinate arrangement has a `k^42` bound and the short
period parameter is at most `k^4`, the full third-family incidence count is
below its exponential local-lemma threshold. The logarithmic factor in
`M_s = ceil(k^(49/100)) ceil(log k)^2` absorbs the explicit polynomial loss. -/
theorem eventually_oneNinth_third_family_incidence_margin : ∀ᶠ k : ℕ in atTop,
    ∀ h₀ D : ℕ, 0 < h₀ → h₀ ≤ k ^ 4 →
      (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
      (((h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) : ℕ) : ℝ) ≤
        Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) := by
  have hlogBig := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (8196551321814302720000 : ℝ))
  filter_upwards [hlogBig, eventually_ge_atTop (10 : ℕ)] with k hlogBig hk
  intro h₀ D hh₀ hh₀k hD
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hkp : 1 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
  have hlogpos : 0 ≤ Real.log k := by positivity
  have hlog : (8196551321814302720000 : ℝ) ≤ Real.log k := by simpa using hlogBig
  have hpowerBound : (h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) ≤
      k ^ (88 * D + 6) := by
    have hh₀' : h₀ ≤ k ^ 4 := hh₀k
    have hh₀plus : h₀ + 1 ≤ k ^ 5 := by
      have hk2 : 2 ≤ k := by omega
      have hkpow : 0 < k ^ 4 := by positivity
      have hsmall : k ^ 4 + 1 ≤ 2 * k ^ 4 := by omega
      have hpow : 2 * k ^ 4 ≤ k ^ 5 := by
        calc
          2 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right _ hk2
          _ = k ^ 5 := by rw [pow_succ]; exact Nat.mul_comm _ _
      omega
    have hp4 : (k ^ 4) ^ D = k ^ (4 * D) := (pow_mul k 4 D).symm
    have hp42 : (k ^ 42) ^ (2 * D) = k ^ (84 * D) := by
      calc
        (k ^ 42) ^ (2 * D) = k ^ (42 * (2 * D)) := (pow_mul k 42 (2 * D)).symm
        _ = k ^ (84 * D) := by
          have hexp : 42 * (2 * D) = 84 * D := by omega
          exact congrArg (fun n : ℕ => k ^ n) hexp
    calc
      _ ≤ k ^ 5 * (k ^ 4) ^ D * k * (k ^ 42) ^ (2 * D) := by
        gcongr
      _ = k ^ (88 * D + 6) := by
        rw [hp4, hp42]
        calc
          k ^ 5 * k ^ (4 * D) * k * k ^ (84 * D) =
              (k ^ 5 * k ^ (4 * D)) * (k ^ 1 * k ^ (84 * D)) := by
                simp only [pow_one]
                ac_rfl
          _ = k ^ (5 + 4 * D) * k ^ (1 + 84 * D) := by rw [← pow_add, ← pow_add]
          _ = k ^ ((5 + 4 * D) + (1 + 84 * D)) := by rw [← pow_add]
          _ = k ^ (88 * D + 6) := by
            congr 1
            omega
  have hrealPow : (k : ℝ) ^ (88 * D + 6) =
      Real.exp (((88 * D + 6 : ℕ) : ℝ) * Real.log k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hkpos]
    ring
  have hE : ((88 * D + 6 : ℕ) : ℝ) ≤ 182 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    have hD' := hD
    norm_num at hD' ⊢
    nlinarith [hkp]
  have hceilPow : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤
      (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceilLog : Real.log k ≤ (⌈Real.log k⌉₊ : ℝ) := Nat.le_ceil _
  have hscale : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) * (Real.log k) ^ 2 ≤
      (shortRunCodeScale k : ℝ) := by
    unfold shortRunCodeScale
    push_cast
    calc
      _ ≤ (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) * (Real.log k) ^ 2 :=
        mul_le_mul_of_nonneg_right hceilPow (sq_nonneg _)
      _ ≤ (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) *
          (⌈Real.log k⌉₊ : ℝ) ^ 2 := by gcongr
  have hlogMargin : 182 * Real.log k ≤ (Real.log k) ^ 2 / 45035996273704960000 := by
    have h := mul_le_mul_of_nonneg_left hlog hlogpos
      -- `hlog` supplies the fixed lower bound on the logarithm.
    nlinarith [h]
  have hExponent : ((88 * D + 6 : ℕ) : ℝ) * Real.log k ≤
      (shortRunCodeScale k : ℝ) / 45035996273704960000 := by
    calc
      _ ≤ 182 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_right hE hlogpos
      _ ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) * (Real.log k) ^ 2 / 45035996273704960000 := by
        nlinarith [mul_le_mul_of_nonneg_left hlogMargin
          (Real.rpow_nonneg hkpos.le (1677721599 / 3355443200 : ℝ))]
      _ ≤ (shortRunCodeScale k : ℝ) / 45035996273704960000 := by
        exact div_le_div_of_nonneg_right hscale (by norm_num)
  calc
    (((h₀ + 1) * h₀ ^ D * k * (k ^ 42) ^ (2 * D) : ℕ) : ℝ)
        ≤ (k : ℝ) ^ (88 * D + 6) := by exact_mod_cast hpowerBound
    _ = Real.exp (((88 * D + 6 : ℕ) : ℝ) * Real.log k) := hrealPow
    _ ≤ Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) := Real.exp_le_exp.mpr hExponent

/-- The descriptor entropy condition required by `runCode_descriptor_entropy_absorb`
holds eventually at the explicit one-ninth parameter choice. -/

theorem eventually_oneNinth_runCode_entropy : ∀ᶠ k : ℕ in atTop,
    ∀ h M : ℕ, h ≤ 2 * k → M ≤ shortRunCodeScale k →
      (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
        (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 := by
  have hlogPower := Scaling.eventually_rpow_log_le (a := 524287999857 / 1048576000000) (b := 2048000003 / 4096000000)
    (C := 4) (eps := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num)
  have hlogSmall := Scaling.eventually_rpow_log_le (a := 0) (b := 1 / 16777216000) (C := 1) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have habsorb := Scaling.eventually_rpow_le
    (a := 8388607997 / 16777216000) (b := 524287999857 / 1048576000000) (C := 9) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hlogsmall := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlogPower, hlogSmall, hlogsmall, habsorb,
      eventually_ge_atTop (64 : ℕ)] with k hpow hlogpow hlogat habsorb hk64 h M hh hM
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hlog : 1 ≤ Real.log (k : ℝ) := by simpa using hlogat
  have hlogSmall' : Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
    simpa using hlogpow
  have hk49 : 0 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hDlt : ((⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one hk49
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    exact_mod_cast (show (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) by linarith)
  have hLlt : ((⌈Real.log (k : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (le_of_lt (by linarith : 0 < Real.log (k : ℝ)))
    have hsmall := hlogSmall'
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have hadd : Real.log (k : ℝ) + 1 ≤
        (k : ℝ) ^ (1 / 16777216000 : ℝ) + (k : ℝ) ^ (1 / 16777216000 : ℝ) := add_le_add hsmall hone
    have hadd' : Real.log (k : ℝ) + 1 ≤
        2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by simpa [two_mul] using hadd
    have hceil' : (⌈Real.log (k : ℝ)⌉₊ : ℝ) <
        2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := lt_of_lt_of_le hceil hadd'
    exact hceil'.le
  have hD : (shortRunCodeScale k : ℝ) ≤ (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by
    have hpowSmall : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
        ((k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 = (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 16777216000 : ℝ)) 2,
        ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
      norm_num
    have hLsq : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ^ 2 ≤
        (2 * (k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLlt 2
    have hmul := mul_le_mul hDlt hLsq (by positivity) (by positivity)
    have hstep : (shortRunCodeScale k : ℝ) ≤
        8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
      unfold shortRunCodeScale
      push_cast
      change (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) *
        (⌈Real.log (k : ℝ)⌉₊ : ℝ) ^ 2 ≤ _
      calc
        _ ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
            (2 * (k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 := hmul
        _ = 8 * ((k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
            ((k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2) := by ring
        _ = 8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by rw [hpowSmall]
    calc (shortRunCodeScale k : ℝ) ≤ 8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := hstep
      _ ≤ 9 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
        have hnn : (0 : ℝ) ≤ (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) :=
          Real.rpow_nonneg (Nat.cast_nonneg k) _
        linarith
      _ ≤ (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by simpa using habsorb
  have hhNat : (2 * h * k * k + 1 : ℕ) ≤ k ^ 4 := by
    have hh' : (h : ℝ) ≤ 2 * k := by exact_mod_cast hh
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
    have hlarge : 4 * (k : ℝ) ^ 3 + 1 ≤ (k : ℝ) ^ 4 := by
      have hcube : (0 : ℝ) ≤ (k : ℝ) ^ 3 :=
        mul_nonneg (sq_nonneg (k : ℝ)) (by positivity)
      have hprod := mul_nonneg hcube (by linarith : (0 : ℝ) ≤ k - 5)
      have hkcube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
        exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)
      have hprod' : 5 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
        nlinarith [hprod]
      linarith
    have hh2 := mul_le_mul_of_nonneg_right hh' (sq_nonneg (k : ℝ))
    exact_mod_cast (show 2 * (h : ℝ) * (k : ℝ) * (k : ℝ) + 1 ≤ (k : ℝ) ^ 4 by nlinarith [hh2, hlarge])
  have hlogbase : Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ 4 * Real.log k := by
    have hcast : ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hhNat
    calc
      _ ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by positivity) hcast
      _ = 4 * Real.log k := by rw [Real.log_pow]; norm_num
  have hMcast : (M : ℝ) ≤ (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) :=
    le_trans (by exact_mod_cast hM) hD
  have hprod : (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
      4 * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) * Real.log k := by
    calc
      _ ≤ (M : ℝ) * (4 * Real.log k) := mul_le_mul_of_nonneg_left hlogbase (by positivity)
      _ ≤ ((k : ℝ) ^ (524287999857 / 1048576000000 : ℝ)) * (4 * Real.log k) :=
        mul_le_mul_of_nonneg_right hMcast (by positivity)
      _ = _ := by ring
  have htarget := hpow
  have hpowtarget : (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 =
      (1 / 16 : ℝ) * (k : ℝ) ^ (2048000003 / 4096000000 : ℝ) := by
    calc
      _ = ((k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * (k : ℝ) ^ (1 : ℝ)) / 16 := by rw [Real.rpow_one]
      _ = ((k : ℝ) ^ ((-2047999997 / 4096000000 : ℝ) + 1)) / 16 := by rw [← Real.rpow_add hkpos]
      _ = (1 / 16 : ℝ) * (k : ℝ) ^ (2048000003 / 4096000000 : ℝ) := by ring_nf
  rw [hpowtarget]
  exact hprod.trans hpow

/-- If a geometric key-word count has logarithm at most the natural
`k^(51/100) log k` scale, then it and the run descriptors together fit the
low-light union-bound entropy budget. This isolates the remaining geometric
counting obligation from its analytic absorption. -/
theorem eventually_oneNinth_total_runCode_entropy : ∀ᶠ k : ℕ in atTop,
    ∀ N h M : ℕ, h ≤ 2 * k → M ≤ shortRunCodeScale k →
      Real.log (N : ℝ) ≤ (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k →
      Real.log (N : ℝ) + (M : ℝ) *
        Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
          (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 8 := by
  have hkey := Scaling.eventually_rpow_log_le
    (by norm_num : (1677721601 / 3355443200 : ℝ) < 2048000003 / 4096000000)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1 / 16)
  filter_upwards [eventually_oneNinth_runCode_entropy, hkey,
      eventually_ge_atTop (1 : ℕ)] with k hdesc hkey hk N h M hh hM hN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htarget : (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 =
      (1 / 16 : ℝ) * (k : ℝ) ^ (2048000003 / 4096000000 : ℝ) := by
    calc
      _ = ((k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * (k : ℝ) ^ (1 : ℝ)) / 16 := by rw [Real.rpow_one]
      _ = ((k : ℝ) ^ ((-2047999997 / 4096000000 : ℝ) + 1)) / 16 := by rw [← Real.rpow_add hkpos]
      _ = (1 / 16 : ℝ) * (k : ℝ) ^ (2048000003 / 4096000000 : ℝ) := by ring_nf
  have hdesc' := hdesc h M hh hM
  have hkey' : (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k ≤
      (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 := by
    rw [htarget]
    simpa only [one_mul] using hkey
  calc
    Real.log (N : ℝ) + (M : ℝ) *
        Real.log ((2 * h * k * k + 1 : ℕ) : ℝ)
      ≤ (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 +
        (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 16 :=
          add_le_add (hN.trans hkey') hdesc'
    _ = (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 8 := by ring

/-- The source's six logarithmic prime-power factors contribute coefficient
`6/9 = 2/3` at the `k^(51/100) log k` scale. Any fixed `O(D log k)`
arrangement loss is absorbed because `D ≤ 2 k^(49/100)`. -/
theorem eventually_keyWord_count_log_bound (C η : ℝ) (hC : 0 ≤ C)
    (hη : η < 1 / 18) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        Real.log (N : ℝ) ≤ (2 / 3 + 6 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) ≤ (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
  have hpow := Scaling.eventually_rpow_le
    (by norm_num : (1677721599 / 3355443200 : ℝ) < 1677721601 / 3355443200)
    (by positivity : (0:ℝ) ≤ 2 * C)
    (by linarith : (0:ℝ) < 1 / 3 - 6 * η)
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with k hpow hk N D hD hN
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hDterm : C * (D : ℝ) * Real.log k ≤
      (1 / 3 - 6 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
    calc
      C * (D : ℝ) * Real.log k ≤
          C * (2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * Real.log k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (by exact_mod_cast hC)) hklog
      _ = (2 * C * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * Real.log k := by ring
      _ ≤ (1 / 3 - 6 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_right hpow hklog
  calc
    Real.log (N : ℝ) ≤
        (2 / 3 + 6 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
          (1 / 3 - 6 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
      hN.trans (add_le_add (le_refl _) hDterm)
    _ = (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by ring

/-- Quartic affine-floor counting contributes eight prime-power logarithms;
this weaker coefficient than the source's cubic band count still leaves a
strict gap below the total `k^(51/100) log k` budget. -/
theorem eventually_keyWord_count_log_bound_eight (C η : ℝ) (hC : 0 ≤ C)
    (hη : η < 32801554393 / 33554432000000000000) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        Real.log (N : ℝ) ≤ (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) ≤ (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
  have hpow := Scaling.eventually_rpow_le
    (by norm_num : (1677721599 / 3355443200 : ℝ) < 1677721601 / 3355443200)
    (by positivity : (0:ℝ) ≤ 2 * C)
    (by linarith : (0:ℝ) < 32801554393 / 4194304000000000000 - 8 * η)
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with k hpow hk N D hD hN
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hDterm : C * (D : ℝ) * Real.log k ≤
      (32801554393 / 4194304000000000000 - 8 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
    calc
      C * (D : ℝ) * Real.log k ≤
          C * (2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * Real.log k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (by exact_mod_cast hC)) hklog
      _ = (2 * C * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * Real.log k := by ring
      _ ≤ (32801554393 / 4194304000000000000 - 8 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_right hpow hklog
  calc
    Real.log (N : ℝ) ≤
        (4194303967198445607 / 4194304000000000000 + 8 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
          (32801554393 / 4194304000000000000 - 8 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
      hN.trans (add_le_add (le_refl _) hDterm)
    _ = (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by ring

/-- Convert the actual quartic-band count `N ≤ k^(100D+20) q^8`
into the source-shaped logarithmic key-word budget. -/
theorem log_qpow_eight_count_bound {k q D N : ℕ} {η : ℝ}
    (hk : 3 ≤ k) (hD : 1 ≤ D) (hNpos : 0 < N)
    (hN : N ≤ k ^ (100 * D + 20) * q ^ 8)
    (hq : Real.log q ≤ (4194303967198445607 / 33554432000000000000 + η) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k) :
    Real.log (N : ℝ) ≤ (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^
      (1677721601 / 3355443200 : ℝ) * Real.log k + 120 * D * Real.log k := by
  have hqNat : 0 < q := by
    by_contra hq0
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq0
    subst q
    simp at hN
    omega
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hNcast : (N : ℝ) ≤ (k : ℝ) ^ (100 * D + 20) * (q : ℝ) ^ 8 := by
    exact_mod_cast hN
  have hlog := Real.log_le_log (by exact_mod_cast hNpos) hNcast
  have hlogEq : Real.log ((k : ℝ) ^ (100 * D + 20) * (q : ℝ) ^ 8) =
      ((100 * D + 20 : ℕ) : ℝ) * Real.log k + 8 * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogEq] at hlog
  have hDterm : ((100 * D + 20 : ℕ) : ℝ) * Real.log k ≤
      120 * D * Real.log k := by
    have hDcast : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hcoeff : (100 * D + 20 : ℕ) ≤ 120 * D := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff) hklog
  have hqterm := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8)
  calc
    Real.log (N : ℝ) ≤ ((100 * D + 20 : ℕ) : ℝ) * Real.log k +
        8 * Real.log q := hlog
    _ ≤ 120 * D * Real.log k +
        8 * ((4194303967198445607 / 33554432000000000000 + η) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k) :=
      add_le_add hDterm hqterm
    _ = (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
        120 * D * Real.log k := by ring

/-- The run-code scale used by the source is eventually at most eight times
`sqrt k`; this leaves a strict exponent gap against `k^(51/100) log k`. -/
theorem eventually_shortRunCodeScale_le_eight_sqrt : ∀ᶠ k : ℕ in atTop,
    (shortRunCodeScale k : ℝ) ≤ 8 * (k : ℝ) ^ (1711276031 / 3355443200 : ℝ) := by
  have hlogPow := Scaling.eventually_rpow_log_le
    (by norm_num : (0 : ℝ) < 1 / 200)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
  have hscale := Scaling.eventually_rpow_le
    (by norm_num : (1711276031 / 3355443200 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) < 1)
  have hlogsmall := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlogPow, hscale, hlogsmall, eventually_ge_atTop (64 : ℕ)]
    with k hlogpow hscale hlogat hk64
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hlog : 1 ≤ Real.log (k : ℝ) := by simpa using hlogat
  have hlogSmall : Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) := by
    simpa using hlogpow
  have hk49 : 0 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hceilPow : ((⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one hk49
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    exact_mod_cast (show (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) by linarith)
  have hceilLog : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1 / 200 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (le_of_lt (by linarith : 0 < Real.log (k : ℝ)))
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 200 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    have hadd : Real.log (k : ℝ) + 1 ≤
        2 * (k : ℝ) ^ (1 / 200 : ℝ) := by
      calc
        _ ≤ (k : ℝ) ^ (1 / 200 : ℝ) + 1 := by
          simpa [add_comm] using add_le_add_right hlogSmall 1
        _ ≤ 2 * (k : ℝ) ^ (1 / 200 : ℝ) := by
          calc
            _ ≤ (k : ℝ) ^ (1 / 200 : ℝ) + (k : ℝ) ^ (1 / 200 : ℝ) := by
              simpa [add_comm] using add_le_add_left hone ((k : ℝ) ^ (1 / 200 : ℝ))
            _ = 2 * (k : ℝ) ^ (1 / 200 : ℝ) := by ring
    have hceil' : (⌈Real.log (k : ℝ)⌉₊ : ℝ) <
        2 * (k : ℝ) ^ (1 / 200 : ℝ) := lt_of_lt_of_le hceil hadd
    exact_mod_cast hceil'.le
  have hpowmul : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
      ((k : ℝ) ^ (1 / 200 : ℝ)) ^ 2 = (k : ℝ) ^ (1711276031 / 3355443200 : ℝ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 200 : ℝ)) 2,
      ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
    norm_num
  have hceilLogSq : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ^ 2 ≤
      (2 * (k : ℝ) ^ (1 / 200 : ℝ)) ^ 2 := by
    have hdiff : 0 ≤ 2 * (k : ℝ) ^ (1 / 200 : ℝ) -
        ((⌈Real.log k⌉₊ : ℕ) : ℝ) := by linarith [hceilLog]
    have hsum : 0 ≤ 2 * (k : ℝ) ^ (1 / 200 : ℝ) + (⌈Real.log k⌉₊ : ℕ) := by positivity
    have hprod := mul_nonneg hdiff hsum
    nlinarith
  unfold shortRunCodeScale
  push_cast
  calc
    _ ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
        (2 * (k : ℝ) ^ (1 / 200 : ℝ)) ^ 2 := by
      exact mul_le_mul hceilPow hceilLogSq (by positivity) (by positivity)
    _ = 8 * ((k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
        ((k : ℝ) ^ (1 / 200 : ℝ)) ^ 2) := by ring
    _ = 8 * (k : ℝ) ^ (1711276031 / 3355443200 : ℝ) := by rw [hpowmul]

/-- A sharper sub-square-root bound on the run-code cutoff. The logarithmic
ceilings are absorbed with exponent `1/1000`, leaving exponent `123/250 < 1/2`.
This is used for the closest-gap sharpening, which needs `cutoff^2 ≤ k`. -/
theorem eventually_shortRunCodeScale_lt_subsqrt :
    ∀ᶠ k : ℕ in atTop,
      (shortRunCodeScale k : ℝ) < (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by
  have hlogPow := Scaling.eventually_rpow_log_le (a := 0) (b := 1 / 16777216000) (C := 1) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hlogat := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  have habsorb := Scaling.eventually_rpow_le
    (a := 8388607997 / 16777216000) (b := 524287999857 / 1048576000000) (C := 9) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hlogPow, hlogat, habsorb, eventually_ge_atTop (64 : ℕ)]
    with k hlogpow hlogat habsorb hk64
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hlog : 1 ≤ Real.log (k : ℝ) := by simpa using hlogat
  have hlogSmall : Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
    simpa using hlogpow
  have hpowSmall : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
      ((k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 = (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 16777216000 : ℝ)) 2,
      ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
    norm_num
  have hceilPow : ((⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) (1677721599 / 3355443200 : ℝ))
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    exact_mod_cast (show (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) by linarith)
  have hceilLog : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (le_of_lt (by linarith : 0 < Real.log (k : ℝ)))
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) :=
      Real.one_le_rpow hk1 (by norm_num)
    have hadd : Real.log (k : ℝ) + 1 ≤
        2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
      calc
        _ ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) + 1 := by
          calc
            _ = 1 + Real.log (k : ℝ) := by ring
            _ ≤ 1 + (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
              simpa [add_comm] using add_le_add_left hlogSmall 1
            _ = (k : ℝ) ^ (1 / 16777216000 : ℝ) + 1 := by ring
        _ ≤ 2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
          calc
            _ ≤ (k : ℝ) ^ (1 / 16777216000 : ℝ) + (k : ℝ) ^ (1 / 16777216000 : ℝ) := by
              simpa [two_mul] using add_le_add_left hone ((k : ℝ) ^ (1 / 16777216000 : ℝ))
            _ = 2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) := by ring
    exact_mod_cast (lt_of_lt_of_le hceil hadd).le
  have hceilLogSq : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ^ 2 ≤
      (2 * (k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 := by
    have hdiff : 0 ≤ 2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) -
        (⌈Real.log k⌉₊ : ℕ) := by linarith [hceilLog]
    have hsum : 0 ≤ 2 * (k : ℝ) ^ (1 / 16777216000 : ℝ) + (⌈Real.log k⌉₊ : ℕ) := by positivity
    nlinarith [mul_nonneg hdiff hsum]
  have hscale : (shortRunCodeScale k : ℝ) ≤
      8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
    unfold shortRunCodeScale
    push_cast
    calc
      _ ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
          (2 * (k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2 :=
        mul_le_mul hceilPow hceilLogSq (by positivity) (by positivity)
      _ = 8 * ((k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
          ((k : ℝ) ^ (1 / 16777216000 : ℝ)) ^ 2) := by ring
      _ = 8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by rw [hpowSmall]
  calc
    (shortRunCodeScale k : ℝ) ≤ 8 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := hscale
    _ < 9 * (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := by
      have hp : 0 < (k : ℝ) ^ (8388607997 / 16777216000 : ℝ) := Real.rpow_pos_of_pos hkpos _
      nlinarith
    _ ≤ (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by simpa using habsorb

/-- The squared run-code cutoff is eventually smaller than the progression
length; this is the scale condition for the exact closest-return bound. -/
theorem eventually_shortRunCodeScale_sq_lt_k :
    ∀ᶠ k : ℕ in atTop, shortRunCodeScale k ^ 2 < k := by
  filter_upwards [eventually_shortRunCodeScale_lt_subsqrt,
      eventually_ge_atTop (2 : ℕ)] with k hscale hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hscaleR : (shortRunCodeScale k : ℝ) < (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := hscale
  have hpow : ((k : ℝ) ^ (524287999857 / 1048576000000 : ℝ)) ^ 2 =
      (k : ℝ) ^ (524287999857 / 524288000000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    norm_num
  have hsmall : (k : ℝ) ^ (524287999857 / 524288000000 : ℝ) < k := by
    have hexp : (524287999857 / 524288000000 : ℝ) < 1 := by norm_num
    have hkgt1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hkgt1 hexp
  have hsq : (shortRunCodeScale k : ℝ) ^ 2 < k := by
    nlinarith [sq_nonneg ((shortRunCodeScale k : ℝ)), hpow, hsmall]
  exact_mod_cast hsq

/-- All elementary cutoff side conditions needed by the short-return
reduction hold simultaneously for sufficiently large lengths. -/
theorem eventually_shortRunCodeScale_return_bounds :
    ∀ᶠ k : ℕ in atTop,
      0 < shortRunCodeScale k ∧ 2 * shortRunCodeScale k ≤ k ∧
        shortRunCodeScale k ^ 2 ≤ k := by
  have hroot := Scaling.eventually_rpow_le
    (a := 1711276031 / 3355443200) (b := 1) (C := 16) (eps := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hscale := eventually_shortRunCodeScale_le_eight_sqrt
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hroot, hscale, hlog, eventually_shortRunCodeScale_sq_lt_k]
    with k hroot hscale hlog hsq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hdim : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤ shortRunCodeScale k :=
    shortRunCodeScale_ge_dimension k hlog
  have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) :=
    Real.one_le_rpow hk1 (by norm_num)
  have hposR : (0 : ℝ) < shortRunCodeScale k := lt_of_lt_of_le
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hone) hdim
  have htwoR : 2 * (shortRunCodeScale k : ℝ) ≤ k := by
    calc
      _ ≤ 16 * (k : ℝ) ^ (1711276031 / 3355443200 : ℝ) := by nlinarith [hscale]
      _ ≤ k := by simpa using hroot
  have hposN : 0 < shortRunCodeScale k := by exact_mod_cast hposR
  have htwoN : 2 * shortRunCodeScale k ≤ k := by exact_mod_cast htwoR
  have hsqN : shortRunCodeScale k ^ 2 ≤ k := by omega
  exact ⟨hposN, htwoN, hsqN⟩

/-- Add the third-family anchored-incidence factor to the quartic-band key
count. Both the `O(D log k)` key-count term and the anchored factor
`exp(shortRunCodeScale/45035996273704960000)` are absorbed by the remaining entropy margin. -/
theorem eventually_keyWord_and_incidence_log_bound_eight
    (C η : ℝ) (hC : 0 ≤ C) (hη : η < 32801554393 / 33554432000000000000) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N L D : ℕ,
        (0 < N) → (0 < L) →
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        Real.log (N : ℝ) ≤ (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (L : ℝ) ≤ (shortRunCodeScale k : ℝ) / 45035996273704960000 →
        Real.log ((N * L : ℕ) : ℝ) ≤ (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
  have hηgap : 0 < 32801554393 / 4194304000000000000 - 8 * η := by linarith
  have hpowD := Scaling.eventually_rpow_le
    (by norm_num : (1677721599 / 3355443200 : ℝ) < 1677721601 / 3355443200)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
    (by linarith : (0 : ℝ) < (32801554393 / 4194304000000000000 - 8 * η) / 2)
  have hpowS := Scaling.eventually_rpow_log_le (a := 524287999857 / 1048576000000) (b := 1677721601 / 3355443200)
    (C := 1 / 45035996273704960000) (eps := (32801554393 / 4194304000000000000 - 8 * η) / 2)
    (by norm_num) (by norm_num) (by linarith)
  have hscale := eventually_shortRunCodeScale_lt_subsqrt
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hpowD, hpowS, hscale, hlog, eventually_ge_atTop (1 : ℕ)]
      with k hpowD hpowS hscale hlog hk N L D hNpos hLpos hD hN hL
  have hlogk : 1 ≤ Real.log k := by simpa using hlog
  have hDterm : C * (D : ℝ) * Real.log k ≤
      ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
    calc
      _ ≤ (C * (2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ))) * Real.log k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hC)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
      _ = (2 * C * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * Real.log k := by ring
      _ ≤ ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_right hpowD (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
  have hinc : (shortRunCodeScale k : ℝ) / 45035996273704960000 ≤
      ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
    calc
      _ ≤ (1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 45035996273704960000)]
        calc (shortRunCodeScale k : ℝ)
            ≤ (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := hscale.le
          _ = (1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) * 45035996273704960000 := by ring
      _ ≤ ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
        have hlog1 : (1 : ℝ) ≤ Real.log k := hlogk
        have hpos1 : (0 : ℝ) ≤ (1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by positivity
        have hpos2 : (0 : ℝ) ≤ ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) := by
          have hcoef : (0 : ℝ) < (32801554393 / 4194304000000000000 - 8 * η) / 2 := by linarith
          positivity
        calc
          (1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ)
              ≤ (1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) * Real.log k := by
            nth_rewrite 1 [← mul_one ((1 / 45035996273704960000 : ℝ) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ))]
            exact mul_le_mul_of_nonneg_left hlog1 hpos1
          _ ≤ ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) := by
            simpa [mul_assoc] using hpowS
          _ ≤ ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
            nth_rewrite 1 [← mul_one (((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ))]
            exact mul_le_mul_of_nonneg_left hlog1 hpos2
  have hNposR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hLposR : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hmul : ((N * L : ℕ) : ℝ) = (N : ℝ) * (L : ℝ) := by norm_cast
  rw [hmul, Real.log_mul hNposR.ne' hLposR.ne']
  calc
    Real.log (N : ℝ) + Real.log (L : ℝ) ≤
        (4194303967198445607 / 4194304000000000000 + 8 * η : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
          C * D * Real.log k +
          ((32801554393 / 4194304000000000000 - 8 * η) / 2 : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k :=
      add_le_add hN (hL.trans hinc)
    _ = (1 - (32801554393 / 4194304000000000000 - 8 * η) / 2 : ℝ) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
        C * D * Real.log k := by ring
    _ ≤ (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := by
      have hDterm' : C * (D : ℝ) * Real.log k ≤
          ((32801554393 / 4194304000000000000 - 8 * η) / 2) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k := hDterm
      nlinarith [hDterm']

/-- Low-light entropy after multiplying the source key-word family by the
anchored color-word family. This is the scalar bridge needed to feed the two
independent geometric counts into the existing run-code estimate. -/
theorem eventually_oneNinth_source_runCode_entropy_eight_with_incidence
    (C η : ℝ) (hC : 0 ≤ C) (hη : η < 32801554393 / 33554432000000000000) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N L D h M : ℕ,
        0 < N → 0 < L →
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        h ≤ 2 * k → M ≤ shortRunCodeScale k →
        Real.log (N : ℝ) ≤ (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (L : ℝ) ≤ (shortRunCodeScale k : ℝ) / 45035996273704960000 →
        Real.log (N * L : ℝ) + (M : ℝ) *
          Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
            (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 8 := by
  filter_upwards [eventually_keyWord_and_incidence_log_bound_eight C η hC hη,
      eventually_oneNinth_total_runCode_entropy] with k hcount htotal
  intro N L D h M hN hL hD hh hM hNbound hLbound
  have hcombined := hcount N L D hN hL hD hNbound hLbound
  have htotal' := htotal (N * L) h M hh hM
  have hcast : ((N * L : ℕ) : ℝ) = (N : ℝ) * (L : ℝ) := by norm_cast
  rw [hcast] at hcombined htotal'
  exact htotal' hcombined

/-- Full low-light run-code entropy absorption using the quartic band-count
coefficient `47/50 + 8η` and the same explicit descriptor cutoff. -/
theorem eventually_oneNinth_source_runCode_entropy_eight (C η : ℝ)
    (hC : 0 ≤ C) (hη : η < 32801554393 / 33554432000000000000) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D h M : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        h ≤ 2 * k → M ≤ shortRunCodeScale k →
        Real.log (N : ℝ) ≤ (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) + (M : ℝ) *
          Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
            (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 8 := by
  filter_upwards [eventually_keyWord_count_log_bound_eight C η hC hη,
      eventually_oneNinth_total_runCode_entropy] with k hNbound htotal N D h M hD hh hM hN
  exact htotal N h M hh hM (hNbound N D hD hN)

/-- Full low-light run-code entropy absorption under the source-form key-word
count `log N ≤ 6 log q + C D log k`, with `log q ≤ (1/9+η)k^(51/100)log k`
for some fixed `η < 1/18`, and the stated dimension and descriptor cutoffs. -/
theorem eventually_oneNinth_source_runCode_entropy (C η : ℝ) (hC : 0 ≤ C)
    (hη : η < 1 / 18) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D h M : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
        h ≤ 2 * k → M ≤ shortRunCodeScale k →
        Real.log (N : ℝ) ≤ (2 / 3 + 6 * η) * (k : ℝ) ^
          (1677721601 / 3355443200 : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) + (M : ℝ) *
          Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
            (k : ℝ) ^ (-2047999997 / 4096000000 : ℝ) * k / 8 := by
  filter_upwards [eventually_keyWord_count_log_bound C η hC hη,
      eventually_oneNinth_total_runCode_entropy] with k hNbound htotal N D h M hD hh hM hN
  exact htotal N h M hh hM (hNbound N D hD hN)

end OAI.QuantitativeVanDerWaerden


