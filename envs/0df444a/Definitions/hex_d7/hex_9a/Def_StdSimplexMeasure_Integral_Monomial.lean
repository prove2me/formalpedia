-- Prove2me | Definitions.hex_d7.hex_9a.Def_StdSimplexMeasure_Integral_Monomial
-- name    : StdSimplexMeasure_Integral_Monomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:54:05.657113+00:00
-- url     : https://prove2.me/theorems/d79ae96a-afe4-4769-aee5-b9059fdb00f9
-- title:
--   Monomial
-- statement:
--   Definitions and structural lemmas for Monomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Monomial.lean

module
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
@[expose] section
noncomputable section StdSimplexIntegral
namespace MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
end MeasureTheory
end StdSimplexIntegral


