-- Prove2me | Definitions.hex_9b.hex_26.Def_VSubmissionRecordRunCodeGlobalPeriods
-- name    : VSubmissionRecordRunCodeGlobalPeriods
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:05:30.366577+00:00
-- url     : https://prove2.me/theorems/9b26343a-3773-5d3f-8d0e-92ed63734de3
-- title:
--   Van der Waerden module Submission.Record.RunCodeGlobalPeriods
-- statement:
--   Module `Submission.Record.RunCodeGlobalPeriods` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_5b.hex_3a.Def_VSubmissionRecordRunCodeKeyEvents
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open FiniteProbability
open scoped BigOperators

/-- Union of key-only run-code events over every return period up to `H` and
all supplied key words. -/
noncomputable def runCodePositionFlipPeriodFamily {Key : Type*} [Fintype Key] [DecidableEq Key]
    {H k M : ℕ} (keyWords : Finset (Fin k → Key)) (target : Bool) :
    Finset (Key → Bool) :=
  (Finset.range (H + 1)).biUnion fun h =>
    keyWords.biUnion fun key =>
      runCodePositionFlipFamily (h := h) (k := k) (M := M) key target

theorem runCodePositionFlipPeriodFamily_probability_le
    {Key : Type*} [Fintype Key] [DecidableEq Key] {H k M : ℕ}
    (keyWords : Finset (Fin k → Key))
    (hmult : ∀ key ∈ keyWords, ∀ a,
      (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    prob (bernoulliWeight p)
      (runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target) ≤
      ((keyWords.card : ℝ) * (H + 1 : ℝ) *
        ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := by
  classical
  let periods := Finset.range (H + 1)
  change prob (bernoulliWeight p)
      (periods.biUnion fun h =>
        keyWords.biUnion fun key =>
          runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤ _
  have houter := prob_biUnion_le (bernoulliWeight_nonneg hp (by linarith)) periods
    (fun h => keyWords.biUnion fun key =>
      runCodePositionFlipFamily (h := h) (k := k) (M := M) key target)
  have hinner (h : ℕ) (hh : h ∈ periods) :
      prob (bernoulliWeight p)
        (keyWords.biUnion fun key =>
          runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤
        ((keyWords.card : ℝ) *
          ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := by
    have hbi := prob_biUnion_le (bernoulliWeight_nonneg hp (by linarith)) keyWords
      (fun key => runCodePositionFlipFamily (h := h) (k := k) (M := M) key target)
    have hterm (key : Fin k → Key) (hkey : key ∈ keyWords) :
        prob (bernoulliWeight p)
          (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) ≤
        ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4) := by
      exact runCodePositionFlipFamily_probability_le key (hmult key hkey)
        target p hp hpHalf
    have hsum := Finset.sum_le_sum fun key hkey => hterm key hkey
    have hcast : (↑(keyWords.card) : ℝ) = (keyWords.card : ℝ) := rfl
    calc
      _ ≤ ∑ key ∈ keyWords, prob (bernoulliWeight p)
          (runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) := hbi
      _ ≤ ∑ _key ∈ keyWords,
          ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4) := hsum
      _ = (keyWords.card : ℝ) *
          (((2 * h * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4)) := by simp
      _ ≤ (keyWords.card : ℝ) *
          (((2 * H * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hlt : h < H + 1 := Finset.mem_range.mp (by simpa [periods] using hh)
        have hle : h ≤ H := by omega
        have hNat : 2 * h * k * k + 1 ≤ 2 * H * k * k + 1 := by
          calc
            2 * h * k * k + 1 = h * (2 * k * k) + 1 := by ring
            _ ≤ H * (2 * k * k) + 1 := Nat.add_le_add_right
              (Nat.mul_le_mul_right (2 * k * k) hle) 1
            _ = 2 * H * k * k + 1 := by ring
        have hpow : (2 * h * k * k + 1 : ℕ) ^ M ≤
            (2 * H * k * k + 1 : ℕ) ^ M := Nat.pow_le_pow_left hNat M
        exact_mod_cast hpow
      _ = ((keyWords.card : ℝ) *
          ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := by ring
  have hsumouter := Finset.sum_le_sum fun h hh => hinner h hh
  calc
    _ ≤ ∑ h ∈ periods,
        prob (bernoulliWeight p)
          (keyWords.biUnion fun key =>
            runCodePositionFlipFamily (h := h) (k := k) (M := M) key target) := houter
    _ ≤ ∑ _h ∈ periods,
        ((keyWords.card : ℝ) *
          ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := hsumouter
    _ = ((H + 1 : ℝ) * (keyWords.card : ℝ) *
        ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := by
      simp [periods, Finset.sum_const, nsmul_eq_mul]
      ring
    _ = ((keyWords.card : ℝ) * (H + 1 : ℝ) *
        ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M) * Real.exp (-p * k / 4) := by ring

/-- Any event in one key-word/period family is included in the single union
used by the global low-light bound. -/
theorem runCodePositionFlipFamily_subset_periodFamily
    {Key : Type*} [Fintype Key] [DecidableEq Key] {H k M h : ℕ}
    (keyWords : Finset (Fin k → Key)) (key : Fin k → Key)
    (hkey : key ∈ keyWords) (hh : h ≤ H) (target : Bool) :
    runCodePositionFlipFamily (h := h) (k := k) (M := M) key target ⊆
      runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target := by
  intro ξ hξ
  change ξ ∈ (Finset.range (H + 1)).biUnion (fun period =>
    keyWords.biUnion (fun kw =>
      runCodePositionFlipFamily (h := period) (k := k) (M := M) kw target))
  apply Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.mem_biUnion.mpr ⟨key, hkey, ?_⟩
  exact hξ

/-- Entropy absorption for the period-union family. Counting the bounded
period contributes the explicit factor `H + 1` to the key-word count. -/
theorem runCodePositionFlipPeriodFamily_probability_exp_bound
    {Key : Type*} [Fintype Key] [DecidableEq Key] {H k M : ℕ}
    (keyWords : Finset (Fin k → Key))
    (hmult : ∀ key ∈ keyWords, ∀ a,
      (Finset.univ.filter fun i => key i = a).card ≤ 2)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hN : 0 < keyWords.card)
    (hmargin : Real.log ((keyWords.card * (H + 1) : ℕ) : ℝ) +
      (M : ℝ) * Real.log ((2 * H * k * k + 1 : ℕ) : ℝ) ≤ p * k / 8) :
    prob (bernoulliWeight p)
      (runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target) ≤ Real.exp (-p * k / 8) := by
  have hN' : 0 < keyWords.card * (H + 1) := by positivity
  have hbound := runCodePositionFlipPeriodFamily_probability_le
    (H := H) (k := k) (M := M) keyWords hmult
    target p hp hpHalf
  calc
    _ ≤ ((keyWords.card * (H + 1) : ℕ) : ℝ) *
        ((2 * H * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4) := by
          convert hbound using 1
          push_cast
          ring
    _ ≤ Real.exp (-p * k / 8) := by
      exact runCode_total_entropy_absorb (keyWords.card * (H + 1)) H k M p hN' hmargin

end OAI.QuantitativeVanDerWaerden


