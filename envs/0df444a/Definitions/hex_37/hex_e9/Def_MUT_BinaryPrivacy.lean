-- Prove2me | Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy
-- name    : MUT_BinaryPrivacy
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:56:42.152988+00:00
-- url     : https://prove2.me/theorems/37e9c4fa-fe2b-5bcd-b6db-9cbec69c9b6a
-- title:
--   Binary public channels, event privacy, and reconstruction risk
-- statement:
--   A valid channel assigns the probability of output true to each input bit. Privacy compares every finite output event in both input directions. Risk is the larger of the two conditional bit-error probabilities. The explicit symmetric channel has flip probability (1-delta)/(1+exp epsilon).
-- source:
--   MUT-C22 binary model and C22-L1; Dwork–Roth 2014 Definition 2.4 for privacy. The symmetric attainment channel is an explicitly specified exercise construction.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace MindUploadingTheory

open scoped BigOperators

def validBinaryChannel (p : Bool → ℝ) : Prop :=
  ∀ input, 0 ≤ p input ∧ p input ≤ 1

noncomputable def binaryEventProbability
    (p : Bool → ℝ) (input : Bool) (event : Finset Bool) : ℝ :=
  ∑ output ∈ event, if output then p input else 1 - p input

def binaryDifferentialPrivacy (ε δ : ℝ) (p : Bool → ℝ) : Prop :=
  ∀ input other : Bool, ∀ event : Finset Bool,
    binaryEventProbability p input event ≤
      Real.exp ε * binaryEventProbability p other event + δ

noncomputable def binaryWorstError (p : Bool → ℝ) : ℝ :=
  max (p false) (1 - p true)

noncomputable def binaryOptimalChannel (ε δ : ℝ) (input : Bool) : ℝ :=
  if input then 1 - (1 - δ) / (1 + Real.exp ε)
  else (1 - δ) / (1 + Real.exp ε)

end MindUploadingTheory


