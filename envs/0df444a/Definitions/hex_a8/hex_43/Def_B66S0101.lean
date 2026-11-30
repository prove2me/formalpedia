-- Prove2me | Definitions.hex_a8.hex_43.Def_B66S0101
-- name    : B66S0101
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:35:35.40123+00:00
-- url     : https://prove2.me/theorems/a843a138-f55b-578a-b1e3-09f5f2396204
-- title:
--   Finite fixed-layer weighted rates and Bernoulli divergence
-- statement:
--   The two terms in binary relative entropy extend continuously to zero masses by the convention zero times log zero is zero. Optimization keeps every layer weight fixed and varies only its Bernoulli rate.
-- source:
--   Formalized research result, inventory entry S01-01.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace LayerKL

/-- Entropy contribution of a mass `a` relative to a positive reference
mass `b`; the extension convention is `0 log 0 = 0`. -/
def term (a b : ℝ) : ℝ := a*(Real.log a-Real.log b)
def binary (q p : ℝ) : ℝ := term q p + term (1-q) (1-p)
def normalizer (p t : ℝ) : ℝ := p+(1-p)*t

/-- Inverse odds multiplier `t`: 1 is the reference rate, and 0 gives the
saturated rate 1. For t>0 the common log-odds shift is `−log t`. -/
def tilt (p t : ℝ) : ℝ := p/normalizer p t

def rate {I : Type*} [Fintype I] (w q : I → ℝ) : ℝ := ∑ i, w i*q i
def cost {I : Type*} [Fintype I] (w p q : I → ℝ) : ℝ := ∑ i, w i*binary (q i) (p i)
def budget {I : Type*} [Fintype I] (w p : I → ℝ) (t : ℝ) : ℝ := cost w p (fun i => tilt (p i) t)
def saturates {I : Type*} [Fintype I] (w p : I → ℝ) : ℝ := ∑ i, w i*(-Real.log (p i))

def Valid {I : Type*} (q : I → ℝ) : Prop := ∀ i, q i ∈ Set.Icc (0:ℝ) 1

end LayerKL


