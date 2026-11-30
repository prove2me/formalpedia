-- Prove2me | Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
-- name    : SLT_MetricEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:53:26.600222+00:00
-- url     : https://prove2.me/theorems/9db4c96b-8d80-545f-9a46-2fe8439a52af
-- title:
--   Metric Entropy
-- statement:
--   Definitions and structural lemmas for Metric Entropy, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
def metricEntropyOfNat (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else Real.log n
def metricEntropy (eps : ℝ) (s : Set A) : ℝ :=
  match _h : coveringNumber eps s with
  | ⊤ => 0
  | (n : ℕ) => metricEntropyOfNat n
def sqrtEntropy (eps : ℝ) (s : Set A) : ℝ :=
  Real.sqrt (metricEntropy eps s)
def metricEntropyENNReal (eps : ℝ) (s : Set A) : ℝ≥0∞ :=
  ENNReal.ofReal (metricEntropy eps s)
def dudleyIntegrand (eps : ℝ) (s : Set A) : ℝ≥0∞ :=
  ENNReal.ofReal (sqrtEntropy eps s)
def entropyIntegralENNReal (s : Set A) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ eps in Set.Ioc (0 : ℝ) D, dudleyIntegrand eps s
def entropyIntegral (s : Set A) (D : ℝ) : ℝ :=
  (entropyIntegralENNReal s D).toReal
def entropyIntegralENNRealTrunc (s : Set A) (δ D : ℝ) : ℝ≥0∞ :=
  ∫⁻ eps in Set.Ioc δ D, dudleyIntegrand eps s
def dyadicRHS_ENNReal (s : Set A) (D : ℝ) (K : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal D *
    ∑ k ∈ Finset.range K,
      ENNReal.ofReal ((2 : ℝ)^(-((k : ℤ) + 1))) *
        dudleyIntegrand (D * (2 : ℝ)^(-((k : ℤ) + 1))) s
  + ENNReal.ofReal (D * (2 : ℝ)^(-(K : ℤ))) *
      dudleyIntegrand (D * (2 : ℝ)^(-(K : ℤ))) s
def dyadicRHS_ENNReal_total (s : Set A) (D : ℝ) (K : ℕ) : ℝ≥0∞ :=
  if K = 0 then ⊤ else dyadicRHS_ENNReal s D K
def dyadicRHS_real (s : Set A) (D : ℝ) (K : ℕ) : ℝ :=
  D * ∑ k ∈ Finset.range K,
    (2 : ℝ)^(-((k : ℤ) + 1)) *
      sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s
  + D * (2 : ℝ)^(-(K : ℤ)) *
      sqrtEntropy (D * (2 : ℝ)^(-(K : ℤ))) s
def entropyIntegralTrunc (s : Set A) (δ D : ℝ) : ℝ :=
  (entropyIntegralENNRealTrunc s δ D).toReal
end


