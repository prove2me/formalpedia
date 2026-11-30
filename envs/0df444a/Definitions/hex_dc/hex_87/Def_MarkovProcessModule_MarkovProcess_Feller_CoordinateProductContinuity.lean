-- Prove2me | Definitions.hex_dc.hex_87.Def_MarkovProcessModule_MarkovProcess_Feller_CoordinateProductContinuity
-- name    : MarkovProcessModule_MarkovProcess_Feller_CoordinateProductContinuity
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-27T20:05:57.804102+00:00
-- url     : https://prove2.me/theorems/dc87dccc-8c1d-47f3-86ea-30d8383087b3
-- title:
--   MarkovProcess.Feller.CoordinateProductContinuity
-- statement:
--   # Continuity of finite-time integrals of coordinate-product terms
--
--   This file proves continuity, under coordinatewise convergence of ordered times, of the
--   finite-time-kernel integral of one `PiContinuousMap.CoordinateProductTerm`.  The proof reduces
--   to the coordinates on which the term has factors and applies the backward `C₀` recursion.
--
--   When there are no active coordinates, the integrand is its scalar coefficient.  That branch
--   uses conservativity to identify the finite-time law as a probability measure; in particular,
--   it never attempts to construct a constant-one element of `C₀`.  This is finite-dimensional
--   analytic infrastructure; no statement about path space is proved here.
--
--   Complete pinned Lean module MarkovProcess.Feller.CoordinateProductContinuity by Scott Armstrong (Apache-2.0). Contains the original definitions, instances, theorems and proofs in their original declaration order. Only local MarkovProcess import directives have been rewritten for Prove2Me; source mathematical declarations are unchanged. The bundle must pass Prove2Me's remote compiler before it can be used as a dependency.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/blob/1f8060caa137731fa08029592019eeaf9d997fe5/MarkovProcess/Feller/CoordinateProductContinuity.lean

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Definitions.hex_b2.hex_14.Def_MarkovProcessModule_MarkovProcess_FiniteTime_CoordinateProductActiveReduction
import Definitions.hex_aa.hex_45.Def_MarkovProcessModule_MarkovProcess_Feller_BackwardC0Integral
import Definitions.hex_f2.hex_86.Def_MarkovProcessModule_MarkovProcess_FiniteTime_KernelRestriction

/-!
# Continuity of finite-time integrals of coordinate-product terms

This file proves continuity, under coordinatewise convergence of ordered times, of the
finite-time-kernel integral of one `PiContinuousMap.CoordinateProductTerm`.  The proof reduces
to the coordinates on which the term has factors and applies the backward `C₀` recursion.

When there are no active coordinates, the integrand is its scalar coefficient.  That branch
uses conservativity to identify the finite-time law as a probability measure; in particular,
it never attempts to construct a constant-one element of `C₀`.  This is finite-dimensional
analytic infrastructure; no statement about path space is proved here.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ZeroAtInfty BigOperators

namespace MarkovProcess.SubMarkovKernelSemigroup

variable {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha] [LocallyCompactSpace alpha] [T2Space alpha]

/-- The finite-time integral of a coordinate-product term varies continuously when every
ordered time coordinate varies continuously. -/
theorem IsFellerKernelSemigroup.tendsto_integral_coordinateProductTerm_finiteTimeKernel
    {P : SubMarkovKernelSemigroup alpha} (hFeller : P.IsFellerKernelSemigroup)
    (hP : P.IsConservative) {X : Type*} {l : Filter X} {n : ℕ}
    {times : X → FiniteOrderedTimes n} {times0 : FiniteOrderedTimes n}
    (ht : ∀ i, Tendsto (fun a ↦ times a i) l (nhds (times0 i)))
    (term : PiContinuousMap.CoordinateProductTerm (Fin n) alpha) (x : alpha) :
    Tendsto (fun a ↦ ∫ path, term.toContinuousMap path ∂finiteTimeKernel P (times a) x) l
      (nhds (∫ path, term.toContinuousMap path ∂finiteTimeKernel P times0 x)) := by
  let A := PiContinuousMap.activeCoordinates term.factors
  by_cases hA : A.card = 0
  · have hActive : PiContinuousMap.activeCoordinates term.factors = ∅ := by
      exact Finset.card_eq_zero.mp hA
    have hTerm (path : Fin n → alpha) :
        term.toContinuousMap path = term.coefficient := by
      rw [PiContinuousMap.CoordinateProductTerm.toContinuousMap_apply_active]
      simp only [PiContinuousMap.CoordinateProductTerm.activeEvaluation, hActive,
        Finset.card_empty, Finset.prod_fin_eq_prod_range, Finset.prod_range_zero, mul_one]
    have hIntegral (u : FiniteOrderedTimes n) :
        ∫ path, term.toContinuousMap path ∂finiteTimeKernel P u x = term.coefficient := by
      let : IsProbabilityMeasure (finiteTimeKernel P u x) :=
        hP.isProbabilityMeasure_finiteTimeLaw P u x
      rw [integral_congr_ae (ae_of_all _ hTerm)]
      simp only [integral_const, probReal_univ, one_smul]
    simp_rw [hIntegral]
    exact tendsto_const_nhds
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hA
    let e := PiContinuousMap.activeOrderEmbedding term.factors
    let ec : Fin (k + 1) ↪o Fin n :=
      (Fin.castOrderIso hk.symm).toOrderEmbedding.trans e
    let factors : Fin (k + 1) → C₀(alpha, ℝ) := fun j ↦
      PiContinuousMap.activeNormalizedFactor term.factors (Fin.cast hk.symm j)
    have htimes : ∀ i, Tendsto (fun a ↦ (times a).restrict ec i) l
        (nhds (times0.restrict ec i)) := by
      intro i
      exact ht (ec i)
    have hIntegral (u : FiniteOrderedTimes n) :
        ∫ path, term.toContinuousMap path ∂finiteTimeKernel P u x =
          term.coefficient * hFeller.backwardC0
            (u.restrict ec) factors x := by
      let g : (Fin (k + 1) → alpha) → ℝ :=
        fun path ↦ ∏ i, factors i (path i)
      have hg : StronglyMeasurable g := by
        exact Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦
          ((factors i).measurable.comp (measurable_pi_apply i)).stronglyMeasurable
      have hpoint : ∀ path : Fin n → alpha,
          term.toContinuousMap path =
            term.coefficient * g (FiniteOrderedTimes.restrictPath ec path) := by
        intro path
        rw [PiContinuousMap.CoordinateProductTerm.toContinuousMap_apply_active]
        simp only [PiContinuousMap.CoordinateProductTerm.activeEvaluation, g,
          factors, FiniteOrderedTimes.restrictPath, ec, e,
          RelEmbedding.coe_trans, Function.comp_apply,
          OrderIso.coe_toOrderEmbedding]
        congr 1
        exact ((Fin.castOrderIso hk.symm).toEquiv.prod_comp
          (fun j ↦ PiContinuousMap.activeNormalizedFactor term.factors j
            (path (PiContinuousMap.activeOrderEmbedding term.factors j)))).symm
      calc
        ∫ path, term.toContinuousMap path ∂finiteTimeKernel P u x =
            ∫ path, term.coefficient *
              g (FiniteOrderedTimes.restrictPath ec path) ∂finiteTimeKernel P u x := by
              apply integral_congr_ae
              exact ae_of_all _ hpoint
        _ = term.coefficient * ∫ path,
              g (FiniteOrderedTimes.restrictPath ec path) ∂finiteTimeKernel P u x := by
              rw [integral_const_mul]
        _ = term.coefficient * ∫ path, g path ∂
              (finiteTimeKernel P u).map (FiniteOrderedTimes.restrictPath ec) x := by
              rw [Kernel.map_apply _ (FiniteOrderedTimes.measurable_restrictPath ec)]
              rw [integral_map
                (FiniteOrderedTimes.measurable_restrictPath ec).aemeasurable
                hg.aestronglyMeasurable]
        _ = term.coefficient * ∫ path, g path ∂
              finiteTimeKernel P (u.restrict ec) x := by
              rw [hP.finiteTimeKernel_map_restrictPath P u ec]
        _ = term.coefficient * hFeller.backwardC0 (u.restrict ec) factors x := by
              rw [hFeller.backwardC0_apply_eq_integral_finiteTimeKernel]
    simp_rw [hIntegral]
    apply tendsto_const_nhds.mul
    have hb := hFeller.tendsto_backwardC0 htimes factors
    have heval : Continuous fun f : C₀(alpha, ℝ) ↦ f x :=
      (ZeroAtInftyContinuousMap.isometry_toBCF (α := alpha) (β := ℝ)).continuous.eval
        continuous_const
    exact heval.continuousAt.tendsto.comp hb
end MarkovProcess.SubMarkovKernelSemigroup


