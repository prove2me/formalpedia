-- Prove2me | Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
-- name    : Carlson_R_SingleIntegral_PositiveRay
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:39:27.826052+00:00
-- url     : https://prove2.me/theorems/64d6e442-b96e-5536-a36a-f8ccd875c553
-- title:
--   Positive Ray
-- statement:
--   Definitions and structural lemmas for Positive Ray, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/PositiveRay.lean

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRPositiveRayIntegral (a : ℂ) (b z : ι → ℂ) : ℂ :=
  ∫ s : ℝ in Set.Ioi 0,
    (s : ℂ) ^ (a - 1) * ∏ i, (z i + (s : ℂ)) ^ (-b i)
end DirichletTransform


