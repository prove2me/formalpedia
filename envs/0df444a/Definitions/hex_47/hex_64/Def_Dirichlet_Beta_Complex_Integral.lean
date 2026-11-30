-- Prove2me | Definitions.hex_47.hex_64.Def_Dirichlet_Beta_Complex_Integral
-- name    : Dirichlet_Beta_Complex_Integral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:48:52.773066+00:00
-- url     : https://prove2.me/theorems/476410bb-4098-42ec-895c-da025001761c
-- title:
--   Integral
-- statement:
--   Definitions and structural lemmas for Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Integral.lean

module
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open Fintype
@[expose] public section
noncomputable section MvBeta
namespace Complex
variable {ι : Type*} [Fintype ι]
section SolidSimplexIntegral
open MeasureTheory MeasurableEquiv
def mvBetaSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def mvBetaIntegral {n : ℕ} (b₀ : ℂ) (b : Fin n → ℂ) : ℂ :=
  ∫ x in mvBetaSimplex n,
    ((1 - ∑ i, x i : ℝ) : ℂ) ^ (b₀ - 1) * ∏ i, (x i : ℂ) ^ (b i - 1)
def mvBetaIntegralOne {n : ℕ} (b : Fin n → ℂ) : ℂ :=
  ∫ x in mvBetaSimplex n, ∏ i, (x i : ℂ) ^ (b i - 1)
abbrev mvBetaIntegrand {n : ℕ} (b₀ : ℂ) (b : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  ((1 - ∑ i, x i : ℝ) : ℂ) ^ (b₀ - 1) * ∏ i, (x i : ℂ) ^ (b i - 1)
end SolidSimplexIntegral
end Complex
end MvBeta


