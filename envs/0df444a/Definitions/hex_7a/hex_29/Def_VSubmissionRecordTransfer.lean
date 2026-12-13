-- Prove2me | Definitions.hex_7a.hex_29.Def_VSubmissionRecordTransfer
-- name    : VSubmissionRecordTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:12:11.970469+00:00
-- url     : https://prove2.me/theorems/7a29aec0-3fb2-5347-beb6-60d8f83296f6
-- title:
--   Van der Waerden module Submission.Record.Transfer
-- statement:
--   Module `Submission.Record.Transfer` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_f3.hex_ab.Def_VSubmissionRecordTarget
import Definitions.hex_99.hex_47.Def_VSubmissionOAICombinatoricsProgressionColoringUniformTransfer
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- This is the remaining construction interface, not the record theorem.
The proof uses the pinned carry-aware digit product, with `K` chosen before `r`. -/
theorem uniformTarget_of_cyclic {c : ℝ} (h : CyclicLowerBound c) : UniformTarget c :=
  uniform_lower_of_cyclicLowerBound h

/-- A uniform lower bound remains valid when its coefficient is decreased. -/
theorem uniformTarget_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : UniformTarget c₂) : UniformTarget c₁ := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 2, ?_⟩
  intro k hk r hr
  have hkK : K ≤ k := (le_max_left K 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hexp : c₁ * k * (Nat.log 2 r : ℝ) ≤ c₂ * k * (Nat.log 2 r : ℝ) := by
    have hkR : (0 : ℝ) ≤ k := by positivity
    have hlog : (0 : ℝ) ≤ (Nat.log 2 r : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hkR) hlog
  have hk1 : 1 ≤ k := by omega
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (k : ℝ) by exact_mod_cast hk1) hexp
  calc
    _ ≤ (k : ℝ) ^ (c₂ * k * (Nat.log 2 r : ℝ)) := hpow
    _ < (W r k : ℝ) := hK k hkK r hr

/-- A proved one-ninth target implies the exact fixed-coefficient statement
used by the trusted leaderboard challenge. -/
theorem trustedUniformLowerBound_of_oneNinth
    (h : UniformTarget (1 / 9 : ℝ)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) <
        (W r k : ℝ) :=
  uniformTarget_mono (by norm_num) h

/-- The precise trusted challenge conclusion follows directly from the
one-ninth cyclic construction interface. -/
theorem trustedUniformLowerBound_of_cyclicOneNinth
    (h : CyclicLowerBound (1 / 9 : ℝ)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) <
        (W r k : ℝ) := by
  exact trustedUniformLowerBound_of_oneNinth (uniformTarget_of_cyclic h)

end OAI.QuantitativeVanDerWaerden


