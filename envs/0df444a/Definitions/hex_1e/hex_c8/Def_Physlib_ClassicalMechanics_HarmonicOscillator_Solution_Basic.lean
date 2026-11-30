-- Prove2me | Definitions.hex_1e.hex_c8.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Solution_Basic
-- name    : Physlib_ClassicalMechanics_HarmonicOscillator_Solution_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:39:35.606427+00:00
-- url     : https://prove2.me/theorems/1ec8418f-25bb-5025-8730-c3809554e959
-- title:
--   Harmonic oscillator trajectories
-- statement:
--   The explicit harmonic oscillator trajectory associated with initial data, with the time derivatives and energy expressions used to study it.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean#L1-L209

import Definitions.hex_b6.hex_6d.Def_Physlib_ClassicalMechanics_EulerLagrange
import Definitions.hex_3b.hex_45.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Basic
import Definitions.hex_a1.hex_b9.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Solution_InitialData
import Definitions.hex_5c.hex_d9.Def_Physlib_Mathematics_Calculus_AdjFDeriv
import Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
import Definitions.hex_8d.hex_8f.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjDeriv
import Definitions.hex_57.hex_18.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjoint
import Definitions.hex_fa.hex_b2.Def_Physlib_Mathematics_VariationalCalculus_HasVarGradient
import Definitions.hex_c4.hex_ba.Def_Physlib_Mathematics_VariationalCalculus_IsLocalizedfunctionTransform
import Definitions.hex_88.hex_1f.Def_Physlib_Mathematics_VariationalCalculus_IsTestFunction
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
import Definitions.hex_30.hex_38.Def_Physlib_SpaceAndTime_Time_Derivatives
import Definitions.hex_da.hex_5e.Def_Physlib_SpaceAndTime_Time_InnerProductSpace
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaneal Sajan, Joseph Tooby-Smith, Lode Vermeulen
-/

/-!
# Basic properties of trajectories

## i. Overview

To each initial condition we association a trajectory. We will prove some basic properties
of these trajectories.

Eventually we will show that these trajectories satisfy the equation of motion, for
now we can think of them as some choice of trajectory associated with the initial conditions.

## ii. Key results

- `trajectory`: The trajectory has the expected sinusoidal form.
- `trajectory_eq`: Definitonal equality for the trajectory.
- `trajectory_zero`: For zero initial conditions, the trajectory is zero.
- `trajectory_contDiff`: The time derivative of the trajectory exists and is smooth.
- `trajectory_velocity`: The velocity has the expected sinusoidal form.
- `trajectory_acceleration`: The acceleration has the expected sinusoidal form.
- `trajectory_position_at_zero`: The trajectory has the correct position at the point the initial
  conditions are specified.
- `lemma trajectory_velocity_at_zero`: The trajectory has the correct velocity at the point the
  initial conditions are specified.
- `trajectory_equationOfMotion`: The trajectories satisfy the equation of motion.

## iii. Table of contents
- A. The trajectory associated with the initial conditions
  - A.1. Definitional equality for the trajectory
- B. The trajectory for zero initial conditions
- C. Smoothness of the trajectories
- D. Velocity of the trajectories
- E. Acceleration of the trajectories
- F. The initial conditions of the trajectories
- G. Trajectories and Equation of motion

## iv. References

References for the classical harmonic oscillator include:

* Landau & Lifshitz, Mechanics, page 58, section 21. [ref: landau_mechanics]
-/

@[expose] public

noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

namespace InitialConditions

/-!

## A. The trajectory associated with the initial conditions

-/

/-- Given initial conditions, the solution to the classical harmonic oscillator. -/
noncomputable def trajectory (IC : InitialConditions) : Time → EuclideanSpace ℝ (Fin 1) := fun t =>
  cos (S.ω * t) • IC.x₀ + (sin (S.ω * t)/S.ω) • IC.v₀

end InitialConditions

end ClassicalMechanics.HarmonicOscillator


