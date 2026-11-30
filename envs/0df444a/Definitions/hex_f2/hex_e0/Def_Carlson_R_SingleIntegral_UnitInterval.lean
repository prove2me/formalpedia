-- Prove2me | Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
-- name    : Carlson_R_SingleIntegral_UnitInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:26:06.975896+00:00
-- url     : https://prove2.me/theorems/f2e0d368-3d9d-5b32-83d6-e69335ccf19e
-- title:
--   Unit Interval
-- statement:
--   Definitions and structural lemmas for Unit Interval, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def singleIntegralKernel (b z : ι → ℂ) (u : ℝ) : ℂ :=
  ∏ i, ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i)
def singleIntegralKernelFDeriv (b z : ι → ℂ) (u : ℝ) :
    (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i,
      ((1 - u : ℂ) + (u : ℂ) * z j) ^ (-b j)) •
    ((-b i * ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i - 1)) •
      ((u : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)))
end DirichletTransform


