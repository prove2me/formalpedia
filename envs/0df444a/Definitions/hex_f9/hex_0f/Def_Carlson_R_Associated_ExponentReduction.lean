-- Prove2me | Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
-- name    : Carlson_R_Associated_ExponentReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:04:33.90737+00:00
-- url     : https://prove2.me/theorems/f90f04ed-e25b-523c-b7c8-6185c6493da6
-- title:
--   Exponent Reduction
-- statement:
--   Definitions and structural lemmas for Exponent Reduction, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean

module
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
public import Definitions.hex_b9.hex_b3.Def_Carlson_Associated_Shift
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


