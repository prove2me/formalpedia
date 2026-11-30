-- Prove2me | Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
-- name    : Carlson_R_SingleIntegral_Series
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:19:43.903095+00:00
-- url     : https://prove2.me/theorems/2bb8df00-6ff3-5b3b-94a5-a4004df6155d
-- title:
--   Series
-- statement:
--   Definitions and structural lemmas for Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Series.lean

module
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRUnitIntervalIntegral (a a' : ℂ) (b z : ι → ℂ) : ℂ :=
  ∫ u : ℝ in Set.Ioo 0 1,
    (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
      ∏ i, ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i)
end DirichletTransform


