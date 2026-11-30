-- Prove2me | solution 1 for OAI.KadisonKastler.TypeIIInfinityFactor.of_starAlgEquiv
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T07:13:28.410113+00:00
-- url     : https://prove2.me/submissions/f16c610e-4fda-4aab-8441-650761421cbf

import Mathlib
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.Tactic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation
import Definitions.hex_c0.hex_f3.Def_Q260K065

section
-- module Solutions.OAIQ075_KS.KadisonKastler_FactorIsomorphism
attribute [-instance] _root_.OAI.BoundedHochschild.WeakAlgebra.closedSubalgebra_starOrderedRing _root_.OAI.ComparatorModel.CurrentMain.boundedFamilyProductCStar _root_.OAI.ComparatorModel.CurrentMain.boundedFamilyProductOrder _root_.OAI.CurrentMain.boundedFamilyProductCStar _root_.OAI.CurrentMain.boundedFamilyProductOrder _root_.OAI.HochschildCStarQuotient.quotientNormedRing _root_.OAI.HochschildCStarQuotient.quotientSeminormedRing _root_.OAI.HochschildComparison.PartialUnitary.instZero _root_.OAI.HochschildCorners.cornerOne _root_.OAI.HochschildCorners.cornerRing _root_.OAI.KadisonKastler.FullMatrixCorner.spatialTransportSubspaceComplete _root_.OAI.KadisonKastler.factorizationCyclicSpace_complete _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.rationalCoreModule _root_.OAI.KadisonSimilarity.isClosed_comap_subtype _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_isClosed _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_smulMemClass _root_.OAI.NaimarkZFC.cornerOne _root_.OAI.NaimarkZFC.cornerRing _root_.OAI.PopaCorner.instOne _root_.OAI.PopaCorner.instRing _root_.OAI.Pureness.NuclearLift.instCStarAlgebraULift_solutions _root_.OAI.Pureness.NuclearLift.instStarRingULift_solutions _root_.OAI.Pureness.NuclearLift.instStarULift_solutions _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions _root_.OAI.KadisonSimilarity.vonNeumann_closed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace OAI

/-! # Algebraic transport of the projection-theoretic factor predicates -/

namespace KadisonKastler

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

private theorem equiv_star (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) (x : Algebra M) :
    e (star x) = star (e x) := e.map_star' x

private theorem equiv_smul (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) (c : ℂ) (x : Algebra M) :
    e (c • x) = c • e x := e.map_smul' c x

theorem ScalarCenter.of_starAlgEquiv (hM : ScalarCenter M)
    (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) : ScalarCenter N := by
  intro x hx hc
  let y : Algebra M := e.symm ⟨x, hx⟩
  have hy (a : Algebra M) : a * y = y * a := by
    apply e.injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (e a).val * (e (e.symm ⟨x, hx⟩)).val =
      (e (e.symm ⟨x, hx⟩)).val * (e a).val
    rw [e.apply_symm_apply]
    exact hc (e a).val (e a).property
  obtain ⟨c, hc⟩ := hM y.val y.property (fun a ha =>
    congrArg Subtype.val (hy ⟨a, ha⟩))
  have he : y = c • (1 : Algebra M) := Subtype.ext hc
  have ht := congrArg e he
  rw [equiv_smul, map_one] at ht
  dsimp only [y] at ht
  rw [e.apply_symm_apply] at ht
  exact ⟨c, congrArg Subtype.val ht⟩

theorem FiniteProjectionIn.of_starAlgEquiv (e : Algebra M ≃⋆ₐ[ℂ] Algebra N)
    (p : Algebra M) (hp : FiniteProjectionIn M p) : FiniteProjectionIn N (e p) := by
  intro v hv hvp
  have hi := congrArg e.symm hv
  rw [map_mul, equiv_star, e.symm_apply_apply] at hi
  have hl := congrArg e.symm hvp
  rw [map_mul, e.symm_apply_apply] at hl
  have he := congrArg e (hp (e.symm v) hi hl)
  rw [map_mul, equiv_star, e.apply_symm_apply] at he
  exact he

theorem nonzero_of_starAlgEquiv (e : Algebra M ≃⋆ₐ[ℂ] Algebra N)
    (hM : (1 : H →L[ℂ] H) ≠ 0) : (1 : K →L[ℂ] K) ≠ 0 := by
  intro hn
  have ht : (1 : Algebra N) = 0 := Subtype.ext hn
  have hs : (1 : Algebra M) = 0 := by
    simpa only [map_one, map_zero] using congrArg e.symm ht
  exact hM (congrArg Subtype.val hs)

theorem ProperlyInfiniteIdentity.of_starAlgEquiv (hM : ProperlyInfiniteIdentity M)
    (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) : ProperlyInfiniteIdentity N where
  nonzero := nonzero_of_starAlgEquiv e hM.nonzero
  isometries := by
    obtain ⟨v, w, hv, hw, hvw⟩ := hM.isometries
    refine ⟨e v, e w, ?_, ?_, ?_⟩
    · have h := congrArg e hv
      rw [map_mul, equiv_star, map_one] at h
      exact h
    · have h := congrArg e hw
      rw [map_mul, equiv_star, map_one] at h
      exact h
    · have h := congrArg e hvw
      rw [map_mul, equiv_star, map_zero] at h
      exact h

end

end KadisonKastler

end OAI
end

section
-- module Solutions.OAIQ075_KS.KadisonKastler_SemifiniteIsomorphism
attribute [-instance] _root_.OAI.BoundedHochschild.WeakAlgebra.closedSubalgebra_starOrderedRing _root_.OAI.ComparatorModel.CurrentMain.boundedFamilyProductCStar _root_.OAI.ComparatorModel.CurrentMain.boundedFamilyProductOrder _root_.OAI.CurrentMain.boundedFamilyProductCStar _root_.OAI.CurrentMain.boundedFamilyProductOrder _root_.OAI.HochschildCStarQuotient.quotientNormedRing _root_.OAI.HochschildCStarQuotient.quotientSeminormedRing _root_.OAI.HochschildComparison.PartialUnitary.instPartialOrder _root_.OAI.HochschildComparison.PartialUnitary.instZero _root_.OAI.HochschildCorners.cornerRing _root_.OAI.HochschildUltrapower.ultrapowerOrder _root_.OAI.KadisonKastler.FullMatrixCorner.spatialTransportSubspaceComplete _root_.OAI.KadisonKastler.factorizationCyclicSpace_complete _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.rationalCoreModule _root_.OAI.KadisonKastler.spectralPartitionNonzeroIndexDecidableEq _root_.OAI.KadisonKastler.spectralPartitionNonzeroIndexFintype _root_.OAI.KadisonSimilarity.isClosed_comap_subtype _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_isClosed _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_smulMemClass _root_.OAI.NaimarkZFC.cornerRing _root_.OAI.PopaCorner.instRing _root_.OAI.Pureness.NuclearLift.instCStarAlgebraULift_solutions _root_.OAI.Pureness.NuclearLift.instStarRingULift_solutions _root_.OAI.Pureness.NuclearLift.instStarULift_solutions _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions _root_.OAI.KadisonSimilarity.vonNeumann_closed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace OAI

/-! # Transport of semifinite factor type under a star isomorphism -/

namespace KadisonKastler

open Generator.Tracial

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

theorem mapAlgebraProjection_mono (e : Algebra M ≃⋆ₐ[ℂ] Algebra N)
    {p q : AlgebraProjection M} (hpq : p ≤ q) :
    mapAlgebraProjection e p ≤ mapAlgebraProjection e q := by
  change e q.val * e p.val = e p.val
  rw [← map_mul]
  exact congrArg e hpq

theorem map_ne_zero (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) {x : Algebra M} (hx : x ≠ 0) :
    e x ≠ 0 := by
  intro h
  apply hx
  apply e.injective
  rwa [map_zero]

theorem TypeIIInfinityFactor.of_starAlgEquiv_oai (hM : TypeIIInfinityFactor M)
    (e : Algebra M ≃⋆ₐ[ℂ] Algebra N) : TypeIIInfinityFactor N where
  factor := hM.factor.of_starAlgEquiv e
  properlyInfinite := hM.properlyInfinite.of_starAlgEquiv e
  semifinite := by
    intro p hp
    let p₀ := mapAlgebraProjection e.symm p
    have hp₀ : p₀.val ≠ 0 := map_ne_zero e.symm hp
    obtain ⟨q, hqp, hq, hqf⟩ := hM.semifinite p₀ hp₀
    refine ⟨mapAlgebraProjection e q, ?_, map_ne_zero e hq, ?_⟩
    · have h := mapAlgebraProjection_mono e hqp
      change e p₀.val * e q.val = e q.val at h
      change p.val * e q.val = e q.val
      simpa only [p₀, mapAlgebraProjection, e.apply_symm_apply] using h
    · exact FiniteProjectionIn.of_starAlgEquiv e q.val hqf
  diffuse := by
    intro p hp hp0
    obtain ⟨q, hq, hq0, hqp, hpq, hqp'⟩ :=
      hM.diffuse (e.symm p) (hp.map e.symm) (map_ne_zero e.symm hp0)
    refine ⟨e q, hq.map e, map_ne_zero e hq0, ?_, ?_, ?_⟩
    · intro he
      apply hqp
      have hh := congrArg e.symm he
      rw [e.symm_apply_apply] at hh
      exact hh
    · have h := congrArg e hpq
      rw [map_mul, e.apply_symm_apply] at h
      exact h
    · have h := congrArg e hqp'
      rw [map_mul, e.apply_symm_apply] at h
      exact h

end

end KadisonKastler

end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.KadisonKastler.TypeIIInfinityFactor.of_starAlgEquiv_oai.{u_1, u_2} := @OAI.KadisonKastler.TypeIIInfinityFactor.of_starAlgEquiv_oai.{u_1, u_2}
