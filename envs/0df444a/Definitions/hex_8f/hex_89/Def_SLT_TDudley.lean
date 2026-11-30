-- Prove2me | Definitions.hex_8f.hex_89.Def_SLT_TDudley
-- name    : SLT_TDudley
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:36:22.410539+00:00
-- url     : https://prove2.me/theorems/8f8939a2-13e7-5e12-8f6c-2d130fb9c83a
-- title:
--   TDudley
-- statement:
--   Definitions and structural lemmas for TDudley, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
namespace TDudley
def IsSubsetENet (s : Set α) (u : Set α) (δ : ℝ) : Prop :=
  u ⊆ s ∧ ∃ hfin : u.Finite, IsENet hfin.toFinset δ s
def subsetENetCard (s : Set α) (δ : ℝ) : ℕ :=
  sInf {n | ∃ u : Finset α, IsSubsetENet s u δ ∧ u.card = n}
def globalOsc (X : α → ℝ) (T : Set α) : ℝ :=
  sSup {X x - X y | (x ∈ T) (y ∈ T)}
def localOsc (X : α → ℝ) (T : Set α) (δ : ℝ) : ℝ :=
  sSup {X x - X y | (x ∈ T) (y ∈ T) (_ : dist x y ≤ δ)}
def dudleyEntropyIntegral (T : Set α) (δ : ℝ) (D : ℝ) : ℝ :=
  ∫ μ in Set.Icc δ D, Real.sqrt (Real.log (subsetENetCard T μ))
def chain_projection {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) (k : ℕ) : α :=
  if h : L ≤ k then u
  else
    pi_map k (chain_projection L pi_map u (k + 1))
termination_by L - k
decreasing_by
  omega
end TDudley
export TDudley (globalOsc localOsc)


