-- Prove2me | Definitions.hex_67.hex_2a.Def_QuantumInfo_ClassicalInfo_Entropy
-- name    : QuantumInfo_ClassicalInfo_Entropy
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:47.710692+00:00
-- url     : https://prove2.me/theorems/672a3b44-c291-5af6-9ebe-18922730b600
-- title:
--   Shannon entropy on finite sets
-- statement:
--   The entropy summand is the negative of a real probability times its natural logarithm. Summing this over a finite distribution gives Shannon entropy.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ClassicalInfo/Entropy.lean#L1-L145

import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Shannon entropy

Definitions and facts about the Shannon entropy function -x*ln(x), both on a single
variable and on a distribution.

There is significant overlap with `Real.negMulLog` and `Real.binEntropy` in Mathlib,
and probably these files could be combined in some form. -/

@[expose] public section

noncomputable section

open NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The one-event entropy function, H₁(p) = -p*ln(p). Uses nits. -/
def H₁ : Prob → ℝ :=
  fun x ↦ Real.negMulLog x

/-- The Shannon entropy of a discrete distribution, H(X) = ∑ H₁(p_x). -/
def Hₛ (d : ProbDistribution α) : ℝ :=
  Finset.sum Finset.univ (fun x ↦ H₁ (d.prob x))


