-- Prove2me | Definitions.hex_90.hex_43.Def_Carlson_R_Basic
-- name    : Carlson_R_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:45:25.820929+00:00
-- url     : https://prove2.me/theorems/9043fb80-b0fd-5e92-bbe4-6ba2211073c2
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def regCarlsonRIntegral (t : ℂ) (b z : ι → ℂ) : ℂ :=
  regCarlsonDirichletAverage b z (fun w ↦ w ^ t)
def carlsonRIntegral (t : ℂ) (b z : ι → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonRIntegral t b z
def carlsonRVariableDomain : Set (ι → ℂ) :=
  {z | ∀ i, z i ∈ carlsonRightHalfPlane}
end DirichletTransform
end CarlsonR


