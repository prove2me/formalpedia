-- Prove2me | Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
-- name    : SeveralComplexVariables_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:11:40.3175+00:00
-- url     : https://prove2.me/theorems/ec320d8e-e406-49a4-aef7-dfa2399444c7
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Basic.lean

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Set
open scoped Classical
section Coordinates
variable {ι F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
end Coordinates
section FiniteDimensional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
end FiniteDimensional
end


