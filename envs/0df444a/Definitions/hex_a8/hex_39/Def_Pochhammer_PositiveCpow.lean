-- Prove2me | Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
-- name    : Pochhammer_PositiveCpow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:25:40.804893+00:00
-- url     : https://prove2.me/theorems/a8399b2b-0eb8-5de5-8102-77e8d1099a79
-- title:
--   Positive Cpow
-- statement:
--   Definitions and structural lemmas for Positive Cpow, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PositiveCpow.lean

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
def positiveCpow (a : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ a else 0
def positiveGammaPower (a : ℂ) (x : ℝ) : ℂ :=
  positiveCpow (a - 1) x / Gamma a
end DirichletTransform
end


