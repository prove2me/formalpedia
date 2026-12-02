-- Prove2me | Definitions.hex_3d.hex_8c.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_FractionalSobolev
-- name    : MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_FractionalSobolev
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T16:22:14.238262+00:00
-- url     : https://prove2.me/theorems/3d8c581a-2f9b-52cc-8aaf-26bd52998ef9
-- title:
--   Fractional Sobolev
-- statement:
--   Definitions and structural lemmas for Fractional Sobolev, from Philipp Svinger (philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Boundary regularity for nonlocal operators with vanishing horizon development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/FractionalSobolev.lean

import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit true
open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
noncomputable def fractionalTestMajor {d : ℕ} (params : OperatorParameters d)
    (L : ℝ≥0) (M : ℝ) (x y : Ambient d) : ℝ :=
  if dist x y < 1 then
    (L : ℝ) ^ 2 * Real.rpow (dist x y) (2 - (d : ℝ) - 2 * params.s)
  else
    4 * M ^ 2 * Real.rpow (dist x y) (-(d : ℝ) - 2 * params.s)
noncomputable def smoothPositivePart (ε t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + ε ^ 2) - ε) / 2
noncomputable def smoothTruncation (ε k t : ℝ) : ℝ :=
  smoothPositivePart ε (t - k) - smoothPositivePart ε (-k)
noncomputable def fractionalSobolevL2Sq {d : ℕ} (Ω : Set (Ambient d))
    (u : Ambient d → ℝ) : ℝ := ∫ x in Ω, ‖u x‖ ^ 2
end MathLeanVanishingHorizonBoundaryReg.Internal


