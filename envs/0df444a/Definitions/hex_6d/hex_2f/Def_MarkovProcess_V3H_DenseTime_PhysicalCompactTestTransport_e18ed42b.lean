-- Prove2me | Definitions.hex_6d.hex_2f.Def_MarkovProcess_V3H_DenseTime_PhysicalCompactTestTransport_e18ed42b
-- name    : MarkovProcess_V3H_DenseTime_PhysicalCompactTestTransport_e18ed42b
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-30T07:59:07.000803+00:00
-- url     : https://prove2.me/theorems/6d2fefa8-15af-4b42-bb08-259f173ed283
-- title:
--   MarkovProcess: MarkovProcess_V3H_DenseTime_PhysicalCompactTestTransport_e18ed42b
-- statement:
--   Source-preserving definitions and embedded lemmas from the pinned Scott Armstrong MarkovProcess Lean library.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_6b.hex_bc.Def_MarkovProcess_V3H_DenseTime_PhysicalReindex_4ed652de
import Definitions.hex_f8.hex_91.Def_MarkovProcess_V3H_FiniteTime_FiniteProductCoordinateNormalForm_522d03e6
import Definitions.hex_c6.hex_f0.Def_MarkovProcess_V3H_FiniteTime_ProjectiveFamily_1eff0efa
import Definitions.hex_9b.hex_c3.Def_MarkovProcess_V3H_Kernel_KernelSemigroup_26332261
import Definitions.hex_f1.hex_28.Def_MarkovProcess_V3H_Time_CountableDenseTime_721ef7df
import Definitions.hex_06.hex_f5.Def_MarkovProcess_V3H_Trajectory_FiniteMarginals_a8fbfae5
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Compact-test transport from physical to dense-time coordinates

This file identifies finite paths labelled by physical rational times with paths labelled by the
corresponding dense times. It pulls compactly supported tests back across this homeomorphism and
rewrites integrals against mapped finite-set kernels.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal CompactlySupported

namespace MarkovProcess.DenseTimePath

open SubMarkovKernelSemigroup

private theorem stronglyMeasurable_coordinatePolynomial
    {I alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
    (terms : List (PiContinuousMap.CoordinateProductTerm I alpha)) :
    StronglyMeasurable (PiContinuousMap.coordinatePolynomial terms) := by
  induction terms with
  | nil =>
      simp only [PiContinuousMap.coordinatePolynomial_nil]
      exact stronglyMeasurable_const
  | cons term terms ih =>
      rw [PiContinuousMap.coordinatePolynomial_cons]
      apply StronglyMeasurable.add _ ih
      have hprod : StronglyMeasurable (fun path : I → alpha ↦
          (term.factors.map fun p ↦ p.2 (path p.1)).prod) := by
        induction term.factors with
        | nil => exact stronglyMeasurable_const
        | cons p factors ihFactors =>
            simp only [List.map_cons, List.prod_cons]
            exact ((p.2.measurable.comp (measurable_pi_apply p.1)).stronglyMeasurable).mul
              ihFactors
      rw [show (term.toContinuousMap : (I → alpha) → ℝ) = fun path ↦
          term.coefficient * (term.factors.map fun p ↦ p.2 (path p.1)).prod by
        funext path
        exact PiContinuousMap.CoordinateProductTerm.toContinuousMap_apply term path]
      exact hprod.const_mul term.coefficient

private theorem stronglyMeasurable_compactlySupported_pi
    {I alpha : Type*} [Fintype I] [TopologicalSpace alpha] [MeasurableSpace alpha]
    [BorelSpace alpha] [T3Space alpha] [LocallyCompactSpace alpha]
    (f : C_c(I → alpha, ℝ)) : StronglyMeasurable f := by
  have hexists (m : ℕ) :
      ∃ terms : List (PiContinuousMap.CoordinateProductTerm I alpha),
        ∀ x, ‖PiContinuousMap.coordinatePolynomial terms x - f x‖ <
          1 / ((m : ℝ) + 1) := by
    have hpositive : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨terms, hterms⟩ :=
      PiContinuousMap.exists_coordinateProductTerms_near_compactlySupported f hpositive
    exact ⟨terms, fun x ↦ by
      rw [PiContinuousMap.coordinatePolynomial_apply]
      exact hterms x⟩
  choose terms hterms using hexists
  apply stronglyMeasurable_of_tendsto Filter.atTop
    (fun m ↦ stronglyMeasurable_coordinatePolynomial (terms m))
  rw [tendsto_pi_nhds]
  intro x
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hscalar : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop
      (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_nhds] at hscalar
  filter_upwards [hscalar epsilon hepsilon] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
  exact (hterms m x).trans_le hm.le

/-- Reindexing finite paths from physical rational times to dense-time labels is a
homeomorphism. -/
noncomputable def pullbackPhysicalSetHomeomorph
    {alpha : Type*} [TopologicalSpace alpha] (J : Finset DenseTime) :
    (denseTimePhysicalSet J → alpha) ≃ₜ (J → alpha) :=
  Homeomorph.piCongrLeft (Y := fun _ : J ↦ alpha) (DenseTime.physicalSetEquiv J).symm

/-- The physical-coordinate homeomorphism has underlying function `pullbackPhysicalSet`. -/
@[simp]
theorem pullbackPhysicalSetHomeomorph_apply
    {alpha : Type*} [TopologicalSpace alpha] (J : Finset DenseTime)
    (path : denseTimePhysicalSet J → alpha) :
    pullbackPhysicalSetHomeomorph J path = pullbackPhysicalSet J path := by
  ext t
  change (Equiv.piCongrLeft (fun _ : J ↦ alpha)
    (DenseTime.physicalSetEquiv J).symm path) t = _
  rw [Equiv.piCongrLeft_apply]
  simp only [pullbackPhysicalSet]
  rw [eqRec_eq_cast, cast_eq]
  rfl

/-- Pull a compactly supported test on dense-time labels back to physical-time labels. -/
noncomputable def pullbackPhysicalSetCompactTest
    {alpha : Type*} [TopologicalSpace alpha] [T2Space alpha]
    (J : Finset DenseTime) (f : C_c(J → alpha, ℝ)) :
    C_c(denseTimePhysicalSet J → alpha, ℝ) :=
  f.comp (pullbackPhysicalSetHomeomorph J).toCocompactMap

/-- Evaluation of a compact test pulled back to physical-time labels. -/
@[simp]
theorem pullbackPhysicalSetCompactTest_apply
    {alpha : Type*} [TopologicalSpace alpha] [T2Space alpha]
    (J : Finset DenseTime) (f : C_c(J → alpha, ℝ))
    (path : denseTimePhysicalSet J → alpha) :
    pullbackPhysicalSetCompactTest J f path = f (pullbackPhysicalSet J path) := by
  rw [pullbackPhysicalSetCompactTest]
  exact congr_arg f (pullbackPhysicalSetHomeomorph_apply J path)

/-- Integration after physical-to-dense reindexing equals integration of the pulled-back compact
test. -/
theorem integral_map_pullbackPhysicalSet
    {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
    [BorelSpace alpha] [LocallyCompactSpace alpha] [T2Space alpha]
    (J : Finset DenseTime) (f : C_c(J → alpha, ℝ))
    (mu : Measure (denseTimePhysicalSet J → alpha)) :
    ∫ y, f y ∂mu.map (pullbackPhysicalSet J) =
      ∫ path, pullbackPhysicalSetCompactTest J f path ∂mu := by
  rw [integral_map (measurable_pullbackPhysicalSet J).aemeasurable
    (stronglyMeasurable_compactlySupported_pi f).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun path ↦ (pullbackPhysicalSetCompactTest_apply J f path).symm

/-- A compact-test integral against a physically indexed finite-set kernel mapped back to dense
labels is the pulled-back integral against the original finite-set kernel. -/
theorem integral_map_finiteSetKernel_pullbackPhysicalSet
    {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
    [BorelSpace alpha] [LocallyCompactSpace alpha] [T2Space alpha]
    (P : SubMarkovKernelSemigroup alpha) (J : Finset DenseTime)
    (f : C_c(J → alpha, ℝ)) (x : alpha) :
    ∫ y, f y ∂(finiteSetKernel P (denseTimePhysicalSet J)).map
        (pullbackPhysicalSet J) x =
      ∫ path, pullbackPhysicalSetCompactTest J f path
        ∂finiteSetKernel P (denseTimePhysicalSet J) x := by
  rw [Kernel.map_apply _ (measurable_pullbackPhysicalSet J)]
  exact integral_map_pullbackPhysicalSet J f
    (finiteSetKernel P (denseTimePhysicalSet J) x)

end MarkovProcess.DenseTimePath


