-- Prove2me | Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
-- name    : Carlson_R_IntegralEvaluation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:57:53.407271+00:00
-- url     : https://prove2.me/theorems/8b39d947-171b-55e9-b84f-c9d36f6d40c6
-- title:
--   Integral Evaluation
-- statement:
--   Definitions and structural lemmas for Integral Evaluation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegralEvaluation.lean

module
public import Definitions.hex_88.hex_86.Def_Carlson_R_SingleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonEulerSegmentIntegral (a a' : ℂ) (b p q : ι → ℂ) : ℂ :=
  ∫ u : ℝ in Set.Ioo 0 1,
    (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
      ∏ i, ((1 - u : ℂ) * p i + (u : ℂ) * q i) ^ (-b i)
def carlsonEndpointRatio (p q : ι → ℂ) : ι → ℂ :=
  fun i => q i / p i
def CompatibleCarlsonSegmentLogs (p q : ι → ℂ) : Prop :=
  ∀ i u, u ∈ Set.Ioo (0 : ℝ) 1 →
    log ((1 - u : ℂ) * p i + (u : ℂ) * q i) =
      log (p i) + log ((1 - u : ℂ) + (u : ℂ) * (q i / p i))
def carlsonEulerRayIntegral (a : ℂ) (b p w : ι → ℂ) : ℂ :=
  ∫ s : ℝ in Set.Ioi 0,
    (s : ℂ) ^ (a - 1) * ∏ i, (p i + (s : ℂ) * w i) ^ (-b i)
def CompatibleCarlsonRayLogs (p w : ι → ℂ) : Prop :=
  ∀ i (s : ℝ), 0 < s →
    log (p i + (s : ℂ) * w i) =
      log (w i) + log (p i / w i + (s : ℂ))
end DirichletTransform
end CarlsonR


