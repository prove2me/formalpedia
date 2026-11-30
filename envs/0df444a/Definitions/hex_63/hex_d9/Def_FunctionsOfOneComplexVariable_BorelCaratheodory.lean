-- Prove2me | Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
-- name    : FunctionsOfOneComplexVariable_BorelCaratheodory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:56:53.62902+00:00
-- url     : https://prove2.me/theorems/63d99d96-4b7f-45b5-9447-e348706e49ce
-- title:
--   Borel Caratheodory
-- statement:
--   Definitions and structural lemmas for Borel Caratheodory, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/FunctionsOfOneComplexVariable/BorelCaratheodory.lean

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
namespace LZCBorelCaratheodory
noncomputable section
noncomputable def boundaryRealSup (g : ℂ → ℂ) (R : ℝ) : ℝ :=
  sSup {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re}
def mobius (a : ℝ) (w : ℂ) : ℂ := w / (2 * a - w)
structure BallToUnitBall (R : ℝ) where
  /-- The underlying function -/
  toFun : ℂ → ℂ
  /-- The function maps the ball of radius R into the closed unit ball -/
  maps_to : Set.MapsTo toFun (Metric.ball 0 R) (Metric.closedBall 0 1)
  /-- The function is holomorphic on the ball -/
  differentiable : DifferentiableOn ℂ toFun (Metric.ball 0 R)
  /-- The function fixes 0 -/
  maps_zero : toFun 0 = 0
namespace BallToUnitBall
instance (R : ℝ) : CoeFun (BallToUnitBall R) (fun _ => ℂ → ℂ) where
  coe := BallToUnitBall.toFun
end BallToUnitBall
end
end LZCBorelCaratheodory


