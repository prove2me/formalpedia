-- Prove2me | Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
-- name    : NullConeWeightedSwap
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T22:27:10.636497+00:00
-- url     : https://prove2.me/theorems/3eb3c9be-c699-4e4c-965e-820fd1919b80
-- title:
--   Two-area weighted swap and cutoff model
-- statement:
--   Each area band has a copy of the label set. A retained label contributes an amplitude of $\sqrt{w_0}$ or $\sqrt{w_1}$ in its respective band. The fixed observable is the negative swap in each paired two-dimensional block. The boost multiplies the second component by the relative phase $z$. The reference response is the change on the normalized full pair, and the signed block subtracts half this response times the squared norm of the cut vector. The definitions also specify Wang’s padded prefix cuts and the five equal-rank cut families in the SHIN09 supplement.
-- source:
--   Xinjun Wang, From open gluing to closed amplitudes on the null cone, §3, equations (5)–(8), https://doi.org/10.5281/zenodo.24571102. Equal-rank cutoff families from the Null-cone amplitude verification project (SHIN09) supplement, https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/pull/1. Adapted for Prove2Me.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sum

/-!
The finite two-area swap model of Xinjun Wang, Theorem 2, and the equal-rank
extension of the SHIN09 cutoff audit. The block uses the unnormalized
matrix element, with the reference response computed on the full pair.
-/

namespace NullCone.WeightedSwap

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The real matrix element of the negative swap on one paired block. -/
def swapForm (x y : ℂ) : ℝ := -(conj x * y + conj y * x).re

/-- The relative boost phase acts on the second component. -/
def swapChange (z x y : ℂ) : ℝ := swapForm x (z * y) - swapForm x y

/-- The normalized response of the fixed, fully retained reference pair. -/
def referenceResponse (w₀ w₁ : ℝ) (z : ℂ) : ℝ :=
  swapChange z (Real.sqrt w₀ : ℂ) (Real.sqrt w₁ : ℂ) / (w₀ + w₁)

def signedBlock (z : ℂ) (δ : ℝ) (x y : ℂ) : ℝ :=
  swapChange z x y - δ / 2 * (conj x * x + conj y * y).re

/-- The unnormalized signed amplitude on finite sets of labels in the two bands. -/
def signedAmplitude {ι : Type*} [DecidableEq ι]
    (w₀ w₁ : ℝ) (z : ℂ) (A B : Finset ι) : ℝ :=
  ∑ j ∈ A ∪ B, signedBlock z (referenceResponse w₀ w₁ z)
    (if j ∈ A then (Real.sqrt w₀ : ℂ) else 0)
    (if j ∈ B then (Real.sqrt w₁ : ℂ) else 0)

/-- The labels of a two-band prefix cut. -/
def prefixCut (a b : ℕ) : Finset (ℕ ⊕ ℕ) := (range a).disjSum (range b)

/-- Wang's padded cycle contains r first-band labels and one second-band label.
In the first band the quotient is the block number and the remainder gives its
position. The second-band label is the last member of each block. -/
def cycleIndex (r : ℕ) : ℕ ⊕ ℕ → ℕ := Sum.elim (fun j => j / r) id

inductive RankRoute
  | aligned | positive | zero | negative | opposed

/-- Partition each band's labels into two countable lists. The stage k uses n = k + 1. -/
def firstBand (k : ℕ) : Finset (ℕ ⊕ ℕ) := prefixCut (5 * (k + 1)) (k + 1)

def firstListCount (r : RankRoute) (k : ℕ) : ℕ :=
  match r with
  | .aligned => 5 * (k + 1)
  | .positive => 2 * (k + 1) + 1
  | .zero => 2 * (k + 1)
  | .negative => 2 * k + 1
  | .opposed => k + 1

def secondBand (r : RankRoute) (k : ℕ) : Finset (ℕ ⊕ ℕ) :=
  prefixCut (firstListCount r k) (6 * (k + 1) - firstListCount r k)

/-- The amplitudes of the five equal-rank routes in units of the reference response times w. -/
def rankValue (r : RankRoute) (k : ℕ) : ℤ :=
  match r with
  | .aligned => 6 * (k + 1 : ℤ)
  | .positive => 2
  | .zero => 0
  | .negative => -2
  | .opposed => -2 * (k + 1 : ℤ)

end
end NullCone.WeightedSwap


