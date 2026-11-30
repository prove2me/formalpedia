-- Prove2me | solution 1 for e7_forward_primitive_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-16T09:38:56.371171+00:00
-- url     : https://prove2.me/submissions/bc2692cf-35f7-4bb8-a15b-a5b00835a870

import Definitions.hex_b6.hex_dc.Def_auto_M04_6e37b463_SolvesMartingaleProblem
import Definitions.hex_2f.hex_a1.Def_auto_M04_6e37b463_UniformBoundedFunction
import Definitions.hex_10.hex_a5.Def_auto_M04_6e37b463_processPast
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a0.hex_cb.Def_e7_forward_primitive
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
open EthierKurtz Classical

theorem e7_forward_primitive_hasDerivAt (q0 : ℝ) (qg : ℝ → ℝ)
    (hqg_cont : Continuous qg) (t : ℝ) :
    HasDerivAt (e7_forward_primitive q0 qg) (qg t) t := by
  unfold e7_forward_primitive
  have h := (hasDerivAt_const t q0).add (hqg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [zero_add] at h
  exact h

theorem solution (q0 : ℝ) (qg : ℝ → ℝ)
    (hqg_cont : Continuous qg) (t : ℝ) :
    HasDerivAt (e7_forward_primitive q0 qg) (qg t) t := by
  unfold e7_forward_primitive
  have h := (hasDerivAt_const t q0).add (hqg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [zero_add] at h
  exact h


