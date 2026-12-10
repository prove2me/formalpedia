-- Prove2me | Definitions.hex_e0.hex_c3.Def_FixedEntropy20261210_Randomized
-- name    : FixedEntropy20261210_Randomized
-- status  : Definition
-- author  : @Somehow
-- created : 2026-12-10T10:33:50.907624+00:00
-- url     : https://prove2.me/theorems/e0c3935e-7c2e-5402-bdf4-944ed6289e98
-- title:
--   Randomized rules for the fixed-negative-entropy oracle
-- statement:
--   A randomized rule samples a seed from a fixed probability space and executes a deterministic transcript rule with that seed. Each run has the same budget $T$. For each fixed valid objective, the objective error is integrable in the seed, and performance is its expectation. A lower bound selects a fixed objective after the algorithm and its seed law are given.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026), randomized model after Contribution 3; author note Randomized serial complexity for fixed-negative-entropy relative smoothness, Section 5 (9 December 2026).

import Definitions.hex_31.hex_d0.Def_FixedEntropy20261210_Oracle
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

noncomputable section

namespace FixedEntropy20261210

structure RandomizedRule (d : ℕ) where
  Seed : Type
  space : MeasurableSpace Seed
  law : @Measure Seed space
  probability : @IsProbabilityMeasure Seed space law
  rule : Seed → Rule d

def ValidRandomized {d : ℕ} (A : RandomizedRule d) (T : ℕ) (L : ℝ) : Prop :=
  letI := A.space
  ∀ F : Oracle d, EntropySmooth L F → Integrable (fun seed => error (A.rule seed) F T) A.law

def expectedError {d : ℕ} (A : RandomizedRule d) (F : Oracle d) (T : ℕ) : ℝ :=
  letI := A.space
  ∫ seed, error (A.rule seed) F T ∂A.law

def RandomAchievable (d T : ℕ) (L bound : ℝ) : Prop :=
  ∃ A : RandomizedRule d, ValidRandomized A T L ∧
    ∀ F : Oracle d, EntropySmooth L F → expectedError A F T ≤ bound

def RandomUnavoidable (d T : ℕ) (L bound : ℝ) : Prop :=
  ∀ A : RandomizedRule d, ValidRandomized A T L →
    ∃ F : Oracle d, EntropySmooth L F ∧ bound ≤ expectedError A F T

end FixedEntropy20261210


