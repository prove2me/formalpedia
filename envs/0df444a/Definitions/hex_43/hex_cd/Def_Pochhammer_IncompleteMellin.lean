-- Prove2me | Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
-- name    : Pochhammer_IncompleteMellin
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:38:39.353497+00:00
-- url     : https://prove2.me/theorems/43cdbc2e-a514-4154-b612-a5f8d1984120
-- title:
--   Incomplete Mellin
-- statement:
--   Definitions and structural lemmas for Incomplete Mellin, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
@[expose] public section
noncomputable section IncompleteMellin
namespace Complex
def mellinSlope (a : ℝ) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t = 0 then derivWithin K (Icc (0 : ℝ) a) 0 else slope K 0 t
def regIncompleteMellin (α : ℂ) (a : ℝ) (K : ℝ → ℂ) : ℂ :=
  (Gamma α)⁻¹ * ∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * K t
def mellinPeanoRemainder (N : ℕ) (a : ℝ) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t = 0 then
    (N.factorial : ℂ)⁻¹ * iteratedDerivWithin N K (Icc (0 : ℝ) a) 0
  else
    (t ^ N : ℝ)⁻¹ • (K t - taylorWithinEval K (N - 1) (Icc (0 : ℝ) a) 0 t)
end Complex
end IncompleteMellin


