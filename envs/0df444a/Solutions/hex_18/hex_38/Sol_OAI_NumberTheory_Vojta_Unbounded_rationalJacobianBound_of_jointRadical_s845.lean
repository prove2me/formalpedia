-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T07:28:01.651338+00:00
-- url     : https://prove2.me/submissions/14c95438-7480-4131-a405-9145de6b63d1

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_bc.hex_3a.Def_OAIQ845VU017
import Definitions.hex_b3.hex_2f.Def_OAIQ845VU018
import Theorems.hex_f2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Exponential_RR_K_SpanCost_log_rootDiscr_s845
import Theorems.hex_a6.hex_e9.Thm_OAI_NumberTheory_Transcendence_Exponential_RR_K_SpanCost_root_one_le_s845

section
-- module Solutions.OAIQ845VU.ABC_Curve_HomogeneousEvaluation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluation of homogeneous polynomials after scaling -/

section

namespace OAI.NumberTheory.ABC.Curve

open MvPolynomial

variable {σ k : Type*} [Field k]
variable {f : MvPolynomial σ k} {d : ℕ}

lemma eval_smul (hf : f.IsHomogeneous d) (c : k) (P : σ → k) :
    eval (c • P) f = c ^ d * eval P f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hm', Finsupp.degree_apply]
  exact mul_left_comm ..

end OAI.NumberTheory.ABC.Curve
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

instance instNontriviallyNormedFieldCompletion : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Place_Value
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

end FinPlace

namespace Place

variable (v : Place K)

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

open Filter

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

end IsSeminorm

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

variable [Fintype ι] [DecidableEq ι]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

end

/-! ## Local lower bound -/

/-! ## Change of basis -/

/-! ## Monotonicity -/

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

theorem light_place (f : Place K → ℝ) :
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl

variable {V : Type v}

variable [AddCommGroup V] [Module K V]

variable (K)

theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

/-! ## The `Good` predicate via agreement at almost all places -/

/-! ## Tests in the completion -/

/-! ## Existence of rounding budgets -/

universe u

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.ABC_HeightBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local absolute values and the absolute logarithmic height -/

section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K ι : Type*} [Field K] [NumberField K]

private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  -- as in Mathlib.NumberTheory.Height.Basic (max_eq_iSup, M. Stoll)
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]

lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]

lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Geometry_MinimaBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive minima: attainment
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}

lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩

lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2

lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)

namespace DiscreteCost

variable (d : DiscreteCost K S h)
include d

lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz

variable [FiniteDimensional K V]

private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩

/-- The minima are attained as the costs of a basis in `S`. -/
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩

lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩

lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl

lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht

theorem minimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))

lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩

lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩

end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Geometry_Lattice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of numbers interface

Classical lattice estimates used for the fixed-dimensional counting
applications of Paper 6. We state the interface for real coordinate spaces
(sup norm). The dimension-dependent constants are deliberately crude.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical
open _root_.MeasureTheory

lemma finite_inter_discrete {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discrete

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

lemma discreteCost_lattice : DiscreteCost ℝ (L : Set E) (‖·‖) where
  span := IsZLattice.span_top
  finite t := ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t))).subset
      (fun x h => ⟨by simpa using h.2, h.1⟩)).image _

lemma latticeMin_pos {i : ℕ} (hi : i < finrank ℝ E) : 0 < latticeMin L i := by
  obtain ⟨x, _, hx, he⟩ := (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le

end

theorem gonError_ge (n) : 1 ≤ gonError n := one_le_pow₀ (by linarith)

open Fintype

universe u

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Geometry_Count
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop

theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs

variable [Module.IsTorsionFree ℤ V]

theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  -- choose a center-or-zero
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))

theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this

variable {ι : Type*}

private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..

/-- Iterated splitting. Think `q t i` = radius at scale t / i-th successive
minimum. The scales can be logarithmic, etc. -/
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _

end Parity

/-! ## Lattice counts -/

namespace GoN

open Metric

variable {E : Type*} [NormedAddCommGroup E]

theorem mem_points {L : Submodule ℤ E} {r : ℝ} {x : E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r := by
  simp [points, and_comm]

theorem points_finite [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    (points L r).Finite := finite_inter_discrete L isBounded_closedBall

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem card_le (r : ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E), max 1 (2 * ((2 * r) / latticeMin L i)) := by
  have span t : Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _, _)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ, norm_smul, Real.norm_ofNat] at h
    exact ⟨span _ hx, by linarith [h.2]⟩
  · intro t
    have hd : DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t := (L : Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf := Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L : Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd, hf,
      (discreteCost_lattice L).range_filter, Finset.card_range, mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1, (norm_sub_le ..).trans (by linarith [hx.2, hy.2])⟩

lemma k_one (n) : k n 1 = n + (2:ℝ) := pow_one _

lemma k_le (n) : Monotone (k n) := fun _ _ h => pow_le_pow_right₀ (by linarith) h

lemma one_le_k (n m) : 1 ≤ k n m := one_le_pow₀ (by linarith)

lemma k_pos (n m) : 0 < k n m := one_pos.trans_le (one_le_k ..)

lemma k_mul (n a b) : k n a * k n b = k n (a+b) := (pow_add ..).symm

lemma nat_le_k (n) : n ≤ k n 1 := by rw [k_one]; simp

lemma k_le_error (n m) (h : m ≤ (n+2)^3) : k n m ≤ gonError n := k_le n h

omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r) : 0 ≤ profile L r := Finset.prod_nonneg (fun _ _ => by positivity)

omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (r : ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))

/-! ## Short basis -/

omit [IsZLattice ℝ L] in
private theorem exists_reduced {n : ℕ} (R : Fin n → ℝ)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ points L (R i)) :
    ∃ a : Basis (Fin n) ℝ E, (∀ i, a i ∈ points L (R i)) ∧
      ∀ i, ∀ x ∈ points L (R i), |a.repr x i| < 1 → a.repr x i = 0 := by
  have hs : {a : Basis (Fin n) ℝ E | ∀ i, a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image _ (fun a : Basis (Fin n) ℝ E => |b.det a|) hs ⟨b, hb⟩
  refine ⟨a, ha, fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c, hc⟩ := Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h := hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c, abs_mul, hc, Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)

theorem lattice_basis_of_small_box {n : ℕ} (hn : finrank ℝ E = n)
    (a : Basis (Fin n) ℝ E) (ha : ∀ i, a i ∈ L)
    (h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = a i := by
  let z (i) : L := ⟨a i, ha i⟩
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range z) := by
    intro x _
    let m (i) := round (a.repr x i)
    let y := ∑ i, m i • z i
    have ey : (y : E) = ∑ i, (m i : ℝ) • a i := by simp [y, z, Int.cast_smul_eq_zsmul]
    have he : (x : E) - y = 0 := by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub, Finsupp.sub_apply, ey, a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin, ZLattice.rank ℝ, hn])
  exact ⟨Basis.mk hi hs, fun i => by rw [Basis.coe_mk]⟩

theorem short_basis {n} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖b i‖ ≤ k n n * latticeMin L i := by
  have hi (i : Fin n) : i.val < finrank ℝ E := hn.symm ▸ i.isLt
  let R (i : Fin n) := k n i.val * latticeMin L i
  have hR i : 0 < R i := mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i : Fin n) (hji : j < i) : k n 1 * R j ≤ R i := by
    unfold R
    rw [← mul_assoc, mul_comm (k n 1), k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d, hd, he⟩ := (discreteCost_lattice L).exists_basis hn
  obtain ⟨a, ha, ha'⟩ := exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i, (he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0 by
    obtain ⟨b, hb⟩ := lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b, fun i => ?_⟩
    rw [← Submodule.norm_coe, hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i, himem, himax⟩ := Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx, ?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j : ‖a.repr x j • a j‖ ≤ R j / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz : a.repr x j = 0
    · rw [hz, zero_smul, norm_zero, mul_zero]
      exact (half_pos (hR i)).le
    have hle : j ≤ i := himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)

/-! ## Volume and count via a short fundamental domain -/

open _root_.MeasureTheory Bornology
open scoped Pointwise ENNReal

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i) : 0 ≤ latticeMin L i := by
  by_cases h : i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s := {t | i < finrank ℝ
    (lowSpan ℝ (L : Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]

omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n) : 0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)

omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn : finrank ℝ E = n) :
    ∃ F, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0 : E) (radius L n) := by
  obtain ⟨b, hb⟩ := short_basis L hn
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨_, ZLattice.isAddFundamentalDomain b μ, fun x hx => ?_⟩
  have hw (i : Fin n) : ‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1) := by
    obtain ⟨hl, hu⟩ := (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul, Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply, Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have := i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall, dist_zero_right, ← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s : Set E} (hs : IsBounded s) (v : ℝ≥0∞) :
    (∑' x : L, if (x : E) ∈ s then v else 0) = (s ∩ L).ncard * v := by
  let t := {x : L | (x : E) ∈ s}
  have e : Subtype.val '' t = s ∩ L := by ext; simp [t, and_comm]
  have ht : t.Finite := Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e, Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s := ht.toFinset)
      (fun x hx => ite_eq_right (fun h : (x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => ite_eq_left (ht.mem_toFinset.mp hx))

theorem measure_compare {n} (hn : finrank ℝ E = n)
    {s t : Set E} (ht : IsBounded t)
    (h : ∀ x ∈ s, closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t := by
  have : VAddInvariantMeasure L E μ := ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F, hF, hf⟩ := domain L μ hn
  have hdist (x : L) {y : E} (hy : y ∈ x +ᵥ F) : dist y x ≤ radius L n := by
    obtain ⟨z, hz, rfl⟩ := hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have : μ s ≤ (t ∩ L).ncard * μ F := by
      rw [hF.measure_eq_tsum', ← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he : s ∩ (x +ᵥ F) = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he, measure_empty]
    have hfb := isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs : IsBounded s := ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have : (s ∩ L).ncard * μ F ≤ μ t := by
      rw [hF.measure_eq_tsum' t, ← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy), hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this

/-! ## Covolume and product of minima -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn : finrank ℝ E = n) {r : ℝ} (hr : radius L n ≤ r) :
    profile L r * prodMin L n = r^n := by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E), ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos := latticeMin_pos L hi
  have hle : latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j := finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle), div_mul_cancel₀ _ hpos.ne']

end GoN

/-! ## Coordinate case -/

open _root_.MeasureTheory Fintype

open GoN

/-! ## Mahler compactness -/

open Matrix

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding _root_.MeasureTheory
open scoped NNReal ENNReal

private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _

private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop

theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h

private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1

theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w

theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha

/-! ## Finiteness -/

/-! ## Many scalar multiples -/

/-! ## Counting in fibers -/

/-! ## Asymptotic lower count -/

/-! ## Parity upper bound -/

/-! ## Counting for all radii -/

/-! ## Sum of minima -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Deep_RZ_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Riemann–Zariski space of a field extension

Points are all valuation subrings; the membership predicates form an open subbasis.
We also consider the subspace over an arbitrary set of elements (valuation subrings
containing them). This is spectral, e.g. directly by ultrafilters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology TopologicalSpace Spectral

namespace RZ

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-! ## The relative space -/

/-! ## Functoriality -/

section

open ValuationSubring

variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local iff the source
is precisely the restriction of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out (1-1) (4-1)
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

instance instIsLocalHomSubtypeMemValuationSubringComapRingHomValuationMap (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end

/-! ## Everywhere regular functions -/

end RZ
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Exponential_RR_FieldSpanningCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field costs

## Cost of spanning a number field

Small root discriminant implies small integers spanning the field.
Indeed multiplication followed by a nonzero functional has full rank,
so has a perfect matching in a minima basis. Now multiply each pair
to see the functional cannot vanish on all products within the cost.
This file proves the resulting estimate for the
`Arith.Gauge.fieldLoss`. All estimates are existential.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Arith GoN Metric _root_.MeasureTheory Real Module

namespace SpanCost

-- Variant of GoN.covol_estimate.
lemma prodMin_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 < r → r ^ n ≤ μ.real (closedBall 0 r)) :
    prodMin L n ≤ 8 ^ n * ZLattice.covolume L μ := by
  subst n
  let r := GoN.radius L (finrank ℝ E) + 1
  have hr : GoN.radius L (finrank ℝ E) < r := lt_add_one _
  have hp : 0 < profile L r := Finset.prod_pos (fun _ _ => by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [profile_mul L rfl hr.le, ← mul_assoc, mul_comm _ (8 ^ _)]
  refine (hμ r ((radius_nonneg ..).trans_lt hr)).trans ?_
  refine (measure_compare L μ rfl (s := closedBall 0 r) (t := closedBall 0 (2*r))
    isBounded_closedBall (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))).1.trans
        (mul_le_mul_of_nonneg_right ?_ (ZLattice.covolume_pos L μ).le)
  refine (card_le L (2*r)).trans (le_trans ?_ (profile_scale L (by norm_num) le_rfl r))
  simp_rw [← mul_div_assoc, ← mul_assoc, show (2 : ℝ) * 2 * 2 = 8 by norm_num]
  exact le_rfl

open NumberField

open mixedEmbedding
open scoped NNReal Classical
variable (K : Type*) [Field K] [NumberField K]
local notation "n" => Module.finrank ℚ K
local notation "L" => mixedEmbedding.integerLattice K

lemma body_eq (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    convexBodyLT K (fun _ => r) = ball 0 (r : ℝ) := by
  rw [Prod.mk_zero_zero.symm, ← ball_prod_same, ball_pi _ hr, ball_pi _ hr]
  rfl

lemma vol (r : ℝ) (hr : 0 < r) :
    r ^ n ≤ volume.real (closedBall (0 : mixedSpace K) r) := by
  refine le_trans ?_ (measureReal_mono ball_subset_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb : convexBodyLT K (fun _ => ⟨r,hr.le⟩) = ball 0 r := body_eq K _ hr
  erw [measureReal_def, ← hb, convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor K)

lemma touch (b : Basis (Fin n) ℚ K) (f : Dual ℚ K) (hf : f ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (b i * b (σ i)) ≠ 0 := by
  let M := Matrix.of fun j i => f (b i * b j)
  have det : M.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x := ∑ i, v i • b i
    have hx : x ≠ 0 := fun h => hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v h))
    have vanish : f.comp (LinearMap.mulLeft ℚ x) = 0 := by
      refine b.ext fun j => ?_
      change f (x * b j) = 0
      dsimp only [x]
      rw [Finset.sum_mul, map_sum]
      refine Eq.trans ?_ (show M.mulVec v j = 0 from congrFun he j)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      rfl
    apply hf
    ext y
    simpa [hx] using DFunLike.congr_fun vanish (x⁻¹ * y)
  rw [Matrix.det_apply'] at det
  obtain ⟨σ,-,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  exact ⟨σ, fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩

lemma basis :
    ∃ b : Basis (Fin n) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      (∀ i : Fin n, ∀ w : InfinitePlace K, w (b i) ≤ latticeMin L i) := by
  have : NeZero n := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨B,hB,h⟩ := (discreteCost_lattice L).exists_basis (mixedEmbedding.finrank K)
  have hl i : ∃ x : 𝓞 K, mixedEmbedding K x = B i := hB i
  choose x hx using hl
  let b := fun i => (x i : K)
  have hi : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp (mixedEmbedding K).toRatAlgHom.toLinearMap
    simpa only [← show ((mixedEmbedding K).toRatAlgHom.toLinearMap ∘ b) = B from funext hx]
      using B.linearIndependent.restrict_scalars' ℚ
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge,
    fun i => ?_, fun i w => ?_⟩
  · rw [Basis.mk_apply]
    exact (x i).property
  · rw [Basis.mk_apply, latticeMin, ← h i]
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    refine ((convexBodyLT_mem K (fun _ => ⟨r,hr0.le⟩)).mp ?_ w).le
    rw [body_eq _ ⟨r,_⟩ hr0, mem_ball_zero_iff, show mixedEmbedding K (b i) = _ from hx i]
    exact hr

lemma match_small (σ : Equiv.Perm (Fin n)) :
    ∃ i, latticeMin L (i : Fin n) * latticeMin L (σ i) ≤ 64 * rootDiscr K := by
  have : NeZero n := ⟨Module.finrank_pos.ne'⟩
  let m : Fin n → ℝ := fun i => latticeMin L i
  have bound : (∏ i, m i) ≤ 8 ^ n * √|discr K| := by
    unfold m
    rw [Fin.prod_univ_eq_prod_range]
    refine (prodMin_bound L volume (mixedEmbedding.finrank K) (vol K)).trans ?_
    rw [mixedEmbedding.covolume_integerLattice]
    gcongr
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra! h
  have lt : (∏ _ : Fin n, 64 * rootDiscr K) < ∏ i, m i * m (σ i) :=
    Finset.prod_lt_prod_of_nonempty (fun _ _ => by have := root_one_le_s845 K; positivity)
      (fun i _ => h i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, rootDiscr_def,
    Int.cast_abs, rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne _), Finset.prod_mul_distrib,
    Equiv.prod_comp σ m, ← sq] at lt
  have hm i : 0 < m i := latticeMin_pos L (by rw [mixedEmbedding.finrank]; exact i.isLt)
  refine lt.not_ge ((pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (hm i).le)) bound 2).trans ?_)
  rw [mul_pow, sq_sqrt (abs_nonneg _), pow_right_comm]
  norm_num

lemma small_basis :
    ∃ b : Basis (Fin n) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧
      ∀ w : InfinitePlace K, w (b i) ≤ 64 * rootDiscr K := by
  obtain ⟨b,hb,h⟩ := basis K
  let S := {x : K | IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w x ≤ 64 * rootDiscr K}
  have hs : ⊤ ≤ Submodule.span ℚ S := by
    refine (Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)).ge
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨σ,hσ⟩ := touch K b f hne
    obtain ⟨i,hi⟩ := match_small K σ
    refine hσ i ((Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span
      ⟨(hb i).mul (hb (σ i)), fun w => ?_⟩))
    rw [map_mul]
    refine (mul_le_mul (h i w) (h _ w) (w.val.nonneg _) ((w.val.nonneg _).trans (h i w))).trans hi
  let B := Basis.ofSpan hs
  refine ⟨B.reindex (B.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)

lemma spanLoss_le :
    Gauge.spanLoss K ≤ log n + log 64 + log (rootDiscr K) := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Module.finrank_pos
  have hr := root_one_le_s845 K
  have hp : 0 ≤ log n + log 64 + log (rootDiscr K) :=
    add_nonneg (add_nonneg (log_nonneg hn) (by positivity)) (log_nonneg hr)
  obtain ⟨b,h⟩ := small_basis K
  refine max_le hp (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hp,b,fun i => (h i).1,fun w => ?_⟩)
  rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity),
    exp_log (by positivity), mul_assoc]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2 w

lemma fieldLoss_le :
    Gauge.fieldLoss K ≤ 164 + log n + 2 * log (rootDiscr K) := by
  have hD : 0 ≤ log (discr K) := by
    rw [← log_abs]
    exact log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  rw [Gauge.fieldLoss, abs_of_nonneg hD, ← log_rootDiscr_s845]
  linarith only [spanLoss_le K, log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)]

end SpanCost
/-!
## Bounding the root discriminant

If all primes dividing the discriminant divide M, a power of M (exponent
logarithmic in the degree) clears the codifferent. We adapt the estimates
from `Arith.Geometry.HermiteProof`.
-/

open NumberField

end OAI.NumberTheory.Transcendence.Exponential.RR.K
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Fields_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-! ## Change of base -/

/-! ## Algebraic closure -/

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

/-! ## Independence criteria and bases -/

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Fields_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differentials realize the algebraic matroid in characteristic zero

Small API for algebraic independence, algebraicity, closure, change of base
and transcendence degrees via differentials.
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)

variable [CharZero E]

section

variable (F s K L)

@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))

end


/-! ## Change of base -/

section
omit [CharZero E]

variable (K)

theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x

theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩

end


/-! ## Derivations -/

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_LinearNormalization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear normalization over a prescribed infinite subfield

The main theorem is `normalize_over_base`. The coefficients for the linear forms
in a Noether normalization can lie in a prescribed infinite subfield.
-/

section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization

section

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true, if_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end

section

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

end

section

open MvPolynomial

/-- The affine grid over an infinite subfield detects polynomials over the extension field. -/
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]

end

end OAI.NumberTheory.Transcendence.Shared.LinearNormalization
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma dlog_inv (x : K) : dlog k x⁻¹ = - dlog k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← dlog_mul _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, dlog_one]

lemma dlog_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x / y) = dlog k x - dlog k y := by
  rw [div_eq_mul_inv, dlog_mul _ hx (inv_ne_zero hy), dlog_inv, sub_eq_add_neg]

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_Ramification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two finite-place costs

* `penalty` counts at most one step when coordinates aren't all units.
* `ram` counts (ramification index minus one) steps. Summed with
  local weights, it fits under the log root discriminant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter Function Module

variable {K : Type} [Field K] [NumberField K]

section

lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl

lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')

lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step

lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl

section Penalty

variable {I A : Type}

lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := ite_eq_left h

end Penalty

lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)

lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]

end -- public

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Density
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic limit API: density and step prices
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

namespace Ticks

variable {d x : ℝ}

lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)

end Ticks

section NumberField
variable {K : Type} [Field K] [NumberField K]

lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

end NumberField

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Construction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of an arithmetic limit GloballyValuedField

We put a probability density on places in each stage according to local cost sizes.
Taking a limit as in `Spot` gives a GloballyValuedField satisfying product formula for the limiting absolute
values. We also get an integral formula for limits of rescaled totals of other local costs
controlled by the same density.
All limiting places are nonarchimedean and trivial on naturals, by including suitable
controls in the density.
-/

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section NumberField

variable {K : Type} [Field K] [NumberField K]


lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])

end NumberField

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_Elimination
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination for log differentials over a valued field

The main local lemma for isometry, formulated with a log symbol so
it can also track residues.

Setup: algebraically closed valued extension K of a trivially valued
field k of characteristic zero. Let L(x) be dlog(x) (relative to k),
optionally decorated with extra data such as a residue. L must take
values in a module over the valuation ring and obey the log rules:

* multiplicative to additive on nonzero elements, L(0)=0,
* xL(x) additive on the valuation ring.

If an integral linear combination of L-symbols has differential part
in the K-linear span of the dlogs of a subfield E over k, we can rewrite it
as an **integral** combination of L-symbols of elements of E.

Key steps:

1. Algebraic. Induction on degree for an algebraic x. We do an integral
   implicit differentiation of the minimal polynomial; for this to work
   we center it at a point y that is zero or of lower degree, sufficiently
   close to x (take one closest among 0 and all critical points). The necessary
   valuation bound for coefficients comes from splitting the derivative.
2. Transcendental. For E(x), by factoring, we need besides symbols from E
   only L(x-y) for algebraic y. These give a chain of one-generator extensions
   (a closer y also takes care of a farther y), and are detected at differential
   level. This eliminates one transcendental at a time.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Dlog

open Polynomial

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

variable {O : ValuationSubring K} [Module O M] {l : K → M}

namespace IsLog

variable (hl : IsLog O l)
include hl

private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero

private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl

private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)

private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy

private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy

omit hl in
lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constant c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [eval_mul, hy, zero_mul]))
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz

-- Logarithmic implicit differentiation with bounded coefficients.
-- Assume p(r)=0, r p'(r) ≠ 0; normalize terms aᵢ = pᵢ rⁱ / (r p'(r)).
-- Then Σ aᵢ = 0 and Σ i aᵢ = 1, and all aᵢ are integral provided
-- r stays at distance ≥ |r| from all roots of p'. This integrality follows
-- from coeff_bound applied to p': |i aᵢ| ≤ 1.
-- The log rules give Σ aᵢ L(pᵢ) + L(r) = 0.
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [eval_eq_sum, sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))

open IntermediateField

variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)

omit hl [IsAlgClosed K] in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val

include hv

private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [aeval_def, ← eval_map, e, eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, aeval_def, ← eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (X + C y)
  have hdu (z : K) : (derivative u).eval z = aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map, ← aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (X + C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, map_X, map_C]
      rfl
    rw [← he, coeff_map]
    exact h _ (w.coeff i).property

variable [CharZero K]

private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'

omit hv [CharZero K] in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (aeval x p) ∈ U := by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, eval_map, ← aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)

private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]

private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))

/-- Elimination theorem: differential membership up to K-scaling
allows elimination retaining integrality and supplementary data. -/
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩

end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_UnitCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]

private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)

open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a

open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this

lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))

end Dlog

lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_Isometry
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of isometry and residues

Both assertions when the ambient valued field is algebraically closed
are immediate applications of elimination. Descend using extensions
of duals (for isometry) and additive maps between the residue targets
(for residues).
-/

namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog

variable {K : Type} [Field K]

/-- Membership in a finitely generated lattice is detected on duals. -/
lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    -- Project away from x j. The coefficient subtracted is always integral.
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)

open OAI.NumberTheory.Transcendence

variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

local notation "pull" => KaehlerDifferential.map k k K L
local notation "down " P : max => ValuationSubring.comap P (algebraMap K L)
local notation : max "lift " P : max => RZ.valuationMap (B := P) (algebraMap K L) le_rfl

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → down P) (x : ι → K) :
    pull (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, lift P (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L (lift P _)]
  rfl

lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]

variable [CharZero k]

lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h

omit [CharZero k] in
lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x

lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : pull ω ∈ Submodule.span P (Set.range (pull ∘ x))) :
    ω ∈ Submodule.span (down P) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g (pull z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)

lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k (down P))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span (down P) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : pull ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range (pull ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap pull
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩

open IsLocalRing

lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)

lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this

variable {κ : Type} [Field κ]

open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap (down P) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))

lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ down P)
    (red : (down P) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap (down P) ord)
    {ι : Type} (s : Finset ι) (a : ι → down P) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField (down P)) hn
  let g := ResidueField.map (lift P)
  have hfg b z : g (f (red b * z)) = residue P (lift P b) * g (f z) := by
    have e : red b * z = residue (down P) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => lift P (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr

end Dlog

/-- Isometry and residue lemmas, for use in the proof of Theorem A. -/
theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Ultrafield_BoundedHeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height-bounded subfield of an ultraproduct

A scale of interest is the height of a sequence tending to infinity.
Sequences of height big-O of the given scale form a subfield.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Ultrafield

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, CharZero (F i)]

variable {H : ι → ℝ}

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

section

lemma mem_bddHeight {h : Tendsto H u atTop} {x : Ultrafield u F} :
    x ∈ bddHeight h ↔ ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i :=
  Iff.rfl

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_BelyiPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Polynomial

namespace OAI.NumberTheory.Vojta.Unbounded

namespace Belyi

variable {K : Type*} [Field K] [CharZero K]

private lemma compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)

/-! ## Rational marks -/

private lemma exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩

variable (K) in
/-- Identify two marks and introduce no other critical points besides the
three indicated marks. The normalization ensures we can keep 0 and 1 in
the list. -/
private lemma merge {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc,
    fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hd))
      (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (by positivity))
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))

private lemma rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩

private lemma Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩

private lemma rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-! ## From algebraic to rational -/

variable (K) in
/-- The images of the roots of `p` under `f` can be covered by a polynomial
of degree no higher than `p`: take the minimal polynomial of `f mod p`. -/
private lemma cover_images {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)

private lemma algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)

/-! ## Reduced fiber polynomial -/

/-
The root-count rewrites in `dvd_of_dvd_derivative` and `dvd_support_pow`
are adapted from the proof of `Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul`
in Mathlib.FieldTheory.IsAlgClosed.Basic.
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/
/-- Multiplicity argument: `d` divides `P'`, so at every root of `P`, its
multiplicity is at most the multiplicity of `P` minus one. If in addition
every root of `d` is a root of `P`, then `d` divides `P`. -/
private lemma dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  classical
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _

/-- If `P` divides `P' E`, all roots of `P` are roots of `E`.
Thus `P` divides `E ^ deg P`. -/
private lemma dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

/-- With both hypotheses, the quotient `E = P/d` thus still
vanishes at every root of `P`. Here we descend that statement to ℚ. -/
private lemma quotient [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE

end Belyi

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]

/-- Belyi polynomial and polynomial for its marked fibers.
Every prescribed mark goes to 0 or 1 under `R`, since `E` divides `R(R-1)`.
Critical points also go to 0 or 1, since `R'` divides `R(R-1)`.
The power divisibility ensures that `E` vanishes at every point over 0
or 1. -/
theorem exists_belyi (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := Belyi.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ aeval x (derivative R) = 0) :
      aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [natDegree_mul (ne_zero_of_natDegree_gt hR)
      (ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : derivative R ∣ derivative P := by
    unfold P
    rw [derivative_mul, derivative_sub, derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := Belyi.quotient hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hP)
    rw [hE, natDegree_mul hnz.1 hnz.2, natDegree_derivative] at hPdeg
    omega
  · have := map_dvd (aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hx => pow_ne_zero _ hx this

end OAI.NumberTheory.Vojta.Unbounded
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JointRadical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The joint radical bound (interface)

Version of thm:joint in affine coordinates, with the simpler
(larger) field cost used in the main results.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith

variable {K ι : Type} [Field K] [NumberField K]

lemma light_jointRad [Finite ι] {z : ι → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    Gauge.Light (jointRad z) :=
  Gauge.light_iff_eventually.mpr <|
    (Filter.eventually_all.mpr fun i => (Place.eventually_one (h₀ i)).and
      (Place.eventually_one (sub_ne_zero.mpr (Ne.symm (h₁ i))))).mono
      fun _ hv => ite_eq_left hv

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AdjoinCoordinate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appending a coordinate. -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function (update)

variable {I K : Type}

lemma extend_update [DecidableEq I] (x : I → K) (t b : K) (i : I) :
    extend (update x i b) t = update (extend x t) (some i) b := by
  funext k
  cases k <;> simp [Function.update]

variable [Field K] [CharZero K] [DecidableEq I]

omit [DecidableEq I] in
lemma others_le_extend (x : I → K) (i : I) (t : K) :
    others x i ≤ others (extend x t) (some i) := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨some j, fun e => hj (Option.some.inj e), rfl⟩

lemma Move.append {x y : I → K} {d : K} {n : ℕ}
    (h : Move x y d n) (t : K) :
    Move (extend x t) (extend y t) d n := by
  cases h with
  | reflect i a =>
    rw [extend_update]
    exact .reflect (some i) a
  | invert i =>
    rw [extend_update]
    exact .invert (some i)
  | pair i j h =>
    rw [extend_update, extend_update]
    exact .pair (some i) (some j) (by simpa)
  | monic i p hm hd hc =>
    rw [extend_update]
    exact .monic (some i) p hm hd (fun n => others_le_extend _ _ _ (hc n))

lemma Generated.append [Fintype I] {x : I → K} {j : K} {l : Multiset ℕ}
    (h : Generated x j l) (t : K) (a : ℚ) :
    Generated (extend x t) (j / (t - a)) l := by
  induction h with
  | sep h =>
    obtain ⟨c, rfl⟩ := h
    refine .sep ⟨extend c a, ?_⟩
    simp only [Fintype.prod_option, extend_none, extend_some, div_eq_mul_inv]
    exact mul_comm ..
  | step move _ ih =>
    rw [mul_div_assoc]
    exact .step (move.append t) ih

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_BoundedHeightField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interface for interpolation arguments.

We derive a version of (JT), Main l.3167, for **generic sequences**, allowing a variable
rate to address the requirement that the final locus be uniform in all cost exponents.
For the rate hypothesis used with this interface see `NegligibleFieldCost` (Transfer.Statement).
The main arithmetic inputs for (JT) are the joint radical bound and geometry-of-numbers
covering estimate.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace Stage

variable (s : Stage)

lemma inc_range {x} :
    (∃ y, s.inc y = x) ↔ ∃ C, ∀ᶠ i in s.u, height (x.rep i) ≤ C * s.H i :=
  ⟨by rintro ⟨y, rfl⟩; exact (Ultrafield.mem_bddHeight (h := s.tends)).mp y.property,
    fun h => ⟨⟨x, Ultrafield.mem_bddHeight.mpr h⟩, rfl⟩⟩

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Evaluation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic identities on representatives, valid eventually. -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

variable (s : Stage)

lemma ev_height (x : s.K) :
    ∃ C, ∀ᶠ i in s.u, height (s.ev x i) ≤ C * s.H i :=
  s.inc_range.mp ⟨x, rfl⟩

lemma exists_ev (a : ∀ i, s.F i)
    (h : ∃ C, ∀ᶠ i in s.u, height (a i) ≤ C * s.H i) :
    ∃ x : s.K, ∀ᶠ i in s.u, s.ev x i = a i := by
  obtain ⟨C, hc⟩ := h
  have g : ∃ x : s.K, s.inc x = Ultrafield.mk a := by
    refine s.inc_range.mpr ⟨C, ?_⟩
    filter_upwards [hc, Ultrafield.eventually_rep_mk s.u a] with i hi e
    rwa [e]
  obtain ⟨x, hx⟩ := g
  exact ⟨x, by simpa only [ev, hx] using Ultrafield.eventually_rep_mk s.u a⟩

lemma ev_eq (x : s.K) (a : ∀ i, s.F i) :
    (∀ᶠ i in s.u, s.ev x i = a i) ↔ s.inc x = Ultrafield.mk a := by
  rw [← Ultrafield.mk_eq_mk, mk_ev]

lemma ev_ne_zero {x : s.K} (h : x ≠ 0) :
    ∀ᶠ i in s.u, s.ev x i ≠ 0 := by
  rwa [← Ultrafield.mk_ne_zero, mk_ev, map_ne_zero]

lemma ev_one : ∀ᶠ i in s.u,
    s.ev 1 i = 1 := by
  apply (s.ev_eq _ (1)).mpr
  simp

lemma ev_add (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x + y) i = s.ev x i + s.ev y i := by
  apply (s.ev_eq _ (s.ev x + s.ev y)).mpr
  simp

lemma ev_sub (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x - y) i = s.ev x i - s.ev y i := by
  apply (s.ev_eq _ (s.ev x - s.ev y)).mpr
  simp

lemma ev_mul (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x * y) i = s.ev x i * s.ev y i := by
  apply (s.ev_eq _ (s.ev x * s.ev y)).mpr
  simp

lemma ev_div (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x / y) i = s.ev x i / s.ev y i := by
  apply (s.ev_eq _ (s.ev x / s.ev y)).mpr
  simp

lemma ev_pow (x : s.K) (n : ℕ) : ∀ᶠ i in s.u,
    s.ev (x ^ n) i = s.ev x i ^ n := by
  apply (s.ev_eq _ (s.ev x ^ n)).mpr
  simp

lemma ev_inv (x : s.K) : ∀ᶠ i in s.u,
    s.ev (x⁻¹) i = (s.ev x i)⁻¹ := by
  apply (s.ev_eq _ ((s.ev x)⁻¹)).mpr
  simp

lemma ev_ratCast (q : ℚ) :
    ∀ᶠ i in s.u, s.ev q i = q := by
  rw [ev_eq, map_ratCast]
  exact (map_ratCast (Ultrafield.mk.comp (RingHom.pi (fun i => algebraMap ℚ (s.F i)))) q).symm

lemma ev_prod {α : Type} (t : Finset α) (x : α → s.K) :
    ∀ᶠ i in s.u, s.ev (∏ j ∈ t, x j) i = ∏ j ∈ t, s.ev (x j) i := by
  rw [ev_eq, show (fun i => ∏ j ∈ t, s.ev (x j) i) =
    ∏ j ∈ t, s.ev (x j) from by ext; simp]
  simp

lemma ev_sum {α : Type} (t : Finset α) (x : α → s.K) :
    ∀ᶠ i in s.u, s.ev (∑ j ∈ t, x j) i = ∑ j ∈ t, s.ev (x j) i := by
  rw [ev_eq, show (fun i => ∑ j ∈ t, s.ev (x j) i) =
    ∑ j ∈ t, s.ev (x j) from by ext; simp]
  simp

open MvPolynomial in
lemma ev_aeval_mv {α : Type} (x : α → s.K) (p : MvPolynomial α ℚ) :
    ∀ᶠ i in s.u, s.ev (aeval x p) i = aeval (fun j => s.ev (x j) i) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using s.ev_ratCast q
  | add p q hp hq =>
    simp only [map_add]
    filter_upwards [hp, hq, s.ev_add (aeval x p) (aeval x q)] with i a b e
    rwa [← a, ← b]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X]
    filter_upwards [hp, s.ev_mul (aeval x p) (x j)] with i a e
    rwa [← a]

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ValuationsAtVaryingPlaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Vojta.Unbounded.Switch.Stage.mk_ev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {K : Type} [Field K] [Algebra ℚ K]
  (φ : K →+* Ultrafield u F)
  (l : Ultrafilter (Σ i, Place (F i))) (hl : Tendsto Sigma.fst l.toFilter u.toFilter)

include hl

private lemma exists_ring :
    ∃ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) ∧
      ∀ x : K, ∀ b : ∀ i, F i, Ultrafield.mk b = φ x →
        (x ∈ O ↔ ∃ C : PlaceBound,
          ∀ᶠ z in l.toFilter, z.2.abv (b z.1) ≤ Real.exp (C z.2.base)) := by
  let g := (Ultrafield.reindex Sigma.fst hl).comp φ
  refine ⟨(centerRing l Sigma.snd).comap g, fun q => ?_, fun x b hb => ?_⟩
  · rw [ValuationSubring.mem_comap, g.map_rat_algebraMap,
      ← (Ultrafield.mk (u := l)).map_rat_algebraMap, mk_mem_centerRing]
    obtain ⟨C, hC⟩ := exists_abv_placeBound q
    exact ⟨C, Eventually.of_forall fun z => by
      simpa using hC (z.2.comap (algebraMap ℚ _))⟩
  · rw [ValuationSubring.mem_comap, RingHom.comp_apply, ← hb, Ultrafield.reindex_mk,
      mk_mem_centerRing]

/-- Adèlic comparison criterion for an ultrafilter of places. -/
lemma exists_spot :
    ∃ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) ∧
      ∀ {x y : K} {a b : ∀ i, F i}, Ultrafield.mk a = φ x → Ultrafield.mk b = φ y →
        (O.valuation x ≤ O.valuation y ↔ ∃ C : Option Nat.Primes →₀ ℝ,
          ∀ᶠ z in l.toFilter, z.2.abv (a z.1) ≤ Real.exp (C z.2.base) * z.2.abv (b z.1)) := by
  obtain ⟨O, hQ, h⟩ := exists_ring φ l hl
  refine ⟨O, hQ, fun {x y a b} ha hb => ?_⟩
  by_cases hy : y = 0
  · subst y
    rw [map_zero, Ultrafield.mk_eq_zero] at hb
    refine ⟨fun hx => ⟨0, ?_⟩, ?_⟩
    · have : x = 0 := by simpa using hx
      rw [this, map_zero, Ultrafield.mk_eq_zero] at ha
      filter_upwards [hl.eventually ha, hl.eventually hb] with z hz hz'
      rw [hz, hz']
      simp
    · rintro ⟨C, hC⟩
      by_contra! hx
      have hx' : x ≠ 0 := ne_of_apply_ne _ hx.ne'
      have hn : Ultrafield.mk (u := u) a ≠ 0 := by rwa [ha, map_ne_zero]
      obtain ⟨z, hz, hz', hz''⟩ := (hC.and ((hl.eventually hb).and
        (hl.eventually (Ultrafield.mk_ne_zero.mp hn)))).exists
      rw [hz', map_zero, mul_zero] at hz
      exact (z.2.abv.pos hz'').not_ge hz
  have hn : Ultrafield.mk (u := u) b ≠ 0 := by rwa [hb, map_ne_zero]
  rw [← div_le_one₀ (show 0 < O.valuation y from
    pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hy)),
    ← map_div₀, O.valuation_le_one_iff, h _ (a / b) (by rw [Ultrafield.mk_div, ha, hb, map_div₀])]
  refine exists_congr fun _ => eventually_congr ?_
  filter_upwards [hl.eventually (Ultrafield.mk_ne_zero.mp hn)] with z hz
  rw [Pi.div_apply, map_div₀, div_le_iff₀ (z.2.abv.pos hz)]

omit hl in
/-- A local error supported on finitely many rational places eventually
vanishes for an ultrafilter of places escaping each base. -/
lemma eventually_bound_zero (he : ∀ p, ∀ᶠ z in l.toFilter, z.2.base ≠ p)
    (C : Option Nat.Primes →₀ ℝ) :
    ∀ᶠ z in l.toFilter, C z.2.base = 0 := by
  filter_upwards [C.support.eventually_all.mpr fun p _ => he p] with z hz
  exact Finsupp.notMem_support_iff.mp (fun h => hz _ h rfl)

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Compactness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Vojta.Unbounded.Switch.Stage.mk_ev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Varying-place compactness

A spot over a Stage is an ultrafilter of places and associated coarse
valuation on the working field. A valuation comparison means the same
comparison (on representatives) at that ultrafilter of places, up to some
constant factor depending only on the underlying rational place and equal
to one except at finitely many of these. In particular at an escaping spot
(base places go to infinity) it means the exact comparison.

Thus one can transfer a local comparison proved with valuation theory back
to comparisons within the number fields themselves. `Spot.compact` allows
passing from finite data for each spot to joint finite data at all places;
e.g. to obtain a single finite list of charts and a single set of adèlic
error bounds.
-/

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

namespace Spot

variable {s : Stage}

lemma test_exact (p : Spot s) (he : p.Escapes) {x y : s.K} {a b : ∀ i, s.F i}
    (ha : Ultrafield.mk a = s.inc x) (hb : Ultrafield.mk b = s.inc y) :
    p.O.valuation x ≤ p.O.valuation y ↔
      ∀ᶠ z in p.l.toFilter, z.2.abv (a z.1) ≤ z.2.abv (b z.1) := by
  refine (p.test ha hb).trans ⟨?_, fun h => ⟨0, by simpa⟩⟩
  rintro ⟨C, hC⟩
  filter_upwards [hC, RationalCharts.eventually_bound_zero p.l he C] with z hz hz'
  rwa [hz', Real.exp_zero, one_mul] at hz

lemma escapes_of_outside (p : Spot s) {I : Type}
    {x : I → s.K} {S : ∀ i, Finset (Place (s.F i))} (hS : Admissible x S)
    (h : ∀ᶠ z in p.l.toFilter, z.2 ∉ S z.1) : p.Escapes := by
  intro v
  filter_upwards [h, p.proj.eventually (hS.exhaust v)] with z hz he h'
  exact hz (he _ h')

private lemma compact_aux {A B : Type*} {g : Filter A} {f : B → A → Prop}
    [Nonempty B] (hd : Directed (· ≤ ·) f)
    (h : ∀ u : Ultrafilter A, u.toFilter ≤ g → ∃ b, ∀ᶠ z in u.toFilter, f b z) :
    ∃ b, ∀ᶠ z in g, f b z := by
  by_contra bad
  let k b := g ⊓ 𝓟 {z | ¬ f b z}
  have anti {a b} (hab : f a ≤ f b) : k b ≤ k a :=
    inf_le_inf_left _ (principal_mono.mpr (fun z => mt (hab z)))
  have ex : (⨅ b, k b).NeBot := iInf_neBot_of_directed'
    (fun a b => (hd a b).imp fun _ h' => ⟨anti h'.1, anti h'.2⟩)
    (fun b => frequently_iff_neBot.mp (not_eventually.mp (fun hb => bad ⟨_, hb⟩)))
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr ex
  obtain ⟨b, hb⟩ := h u
    ((hu.trans (iInf_le k (Classical.ofNonempty))).trans inf_le_left)
  have : ∀ᶠ z in u.toFilter, ¬ f b z :=
    le_principal_iff.mp ((hu.trans (iInf_le k b)).trans inf_le_right)
  exact (hb.and this).exists.choose_spec.elim (fun h1 h2 => h2 h1)

/-- For an assertion `f b` on sites depending on auxiliary data `b`:
if it gets weaker on enlarging the data, and for each spot one has some
choice for which the assertion holds at the spot, then there are data
such that, for late stages, the assertion holds at every place. -/
lemma compact {B : Type*} [Nonempty B] {f : B → s.Site → Prop}
    (hd : Directed (· ≤ ·) f)
    (h : ∀ p : Spot s, ∃ b, ∀ᶠ z in p.l.toFilter, f b z) :
    ∃ b, ∀ᶠ i in s.u.toFilter, ∀ v, f b ⟨i, v⟩ := by
  have he : ∃ b, ∀ᶠ z in comap Sigma.fst s.u.toFilter, f b z := by
    apply compact_aux hd
    intro u hu
    have hp := map_le_iff_le_comap.mpr hu
    obtain ⟨O, hr, ht⟩ := RationalCharts.exists_spot s.inc u hp
    exact h ⟨u, hp, O, hr, ht⟩
  exact he.imp fun _ hb => (eventually_comap.mp hb).mono fun _ hv _ => hv _ rfl

end Spot
end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalSteps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic facts used in the separated case
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Discreteness, and zero step at infinity. -/
lemma log_add_step_le {v : Place K} {x y : K}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    Real.log (v.abv x) + ArithmeticJacobian.step v ≤ Real.log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv

variable (K)

/-- Mean of an adèlic error from downstairs, independent of number field.
Compare `OAI.NumberTheory.Vojta.Geometry.PlaceBound.weighted_sub_le`. -/
lemma hasMean_base (C : Option Nat.Primes →₀ ℝ) :
    Gauge.HasMean (fun v : Place K => C v.base) (∑ᶠ b, C b) :=
  ⟨Place.hasFiniteSupport_base C.hasFiniteSupport, Place.weighted_base K C.hasFiniteSupport⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison to generated expressions

Pay for a chart using a generated expression, up to slack (eventually
covering any fixed adèlic bound). We will pay one step for the generated
expression at every active place. To make this work:
* pay with slack at small steps;
* pay with the chart's charge where it has one;
* otherwise, detect that some test is a nonunit but the chart's entries
  are all units; use the *strict* clause in the valuative comparison.
  This extra margin pays the step.

More precisely, at a spot (ultrafilter on places) choose a generated
expression by valuative domination. All the comparisons below are
eventual, at this spot.

* Weak valuative comparisons are true up to slack, and strict ones
  are true strictly. Unit behavior at places thus gives unit behavior
  at the valuation, while any valuative unit has log absolute value
  within slack.
* Compare the chart's logarithmic Jacobian with the chosen expression,
  allowing twice the slack. Then we can also include the step penalty
  as guaranteed by the activity condition, using one of the three
  methods above: in the third case one has chart units (thus valuative
  units), and some test has log absolute value at least one step away
  from zero (thus outside slack, thus valuative nonunit).

Finally by compactness just finitely many expressions suffice.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

variable {s : Stage} {I A : Type} (m : Menu s I A)

section Spot
variable (p : Spot s)

private lemma eventually_lt {x y : s.K}
    (h : p.O.valuation x < p.O.valuation y) :
    ∀ᶠ z in p.l.toFilter, z.2.abv (s.ev x z.1) < z.2.abv (s.ev y z.1) := by
  by_contra hh
  apply h.not_ge
  refine (p.test (s.mk_ev y) (s.mk_ev x)).mpr ⟨0, ?_⟩
  simpa using Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)

variable {c : s.ι → Error} (hc : Tendsto c s.u atTop)

include hc

private lemma eventually_loc_le {x y : s.K} (hx : x ≠ 0)
    (h : p.O.valuation x ≤ p.O.valuation y) :
    ∀ᶠ z in p.l.toFilter, loc x z.1 z.2 ≤ c z.1 z.2.base + loc y z.1 z.2 := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  obtain ⟨C, hC⟩ := (p.test (s.mk_ev x) (s.mk_ev y)).mp h
  filter_upwards [hC, p.proj.eventually (tendsto_atTop.mp hc C),
    p.proj.eventually (s.ev_ne_zero hx), p.proj.eventually (s.ev_ne_zero hy)]
    with z hz hc' hx' hy'
  have H := Real.log_le_log (z.2.abv.pos hx') hz
  rw [Real.log_mul (Real.exp_pos _).ne' (z.2.abv.pos hy').ne', Real.log_exp] at H
  exact H.trans (add_le_add_left (hc' _) _)

private lemma eventually_unit {t : s.K} (ht : t ≠ 0) :
    ∀ᶠ z in p.l.toFilter,
      (p.O.valuation t = 1 → |loc t z.1 z.2| ≤ c z.1 z.2.base) ∧
      (z.2.abv (s.ev t z.1) = 1 → p.O.valuation t = 1) := by
  rw [← p.O.valuation.map_one]
  rcases lt_trichotomy (p.O.valuation t) (p.O.valuation 1) with h|h|h
  · filter_upwards [eventually_lt p h, p.proj.eventually s.ev_one] with z hz he
    rw [he, map_one] at hz
    exact ⟨(h.ne · |>.elim), (hz.ne · |>.elim)⟩
  · filter_upwards [eventually_loc_le p hc ht h.le,
      eventually_loc_le p hc one_ne_zero h.ge, p.proj.eventually s.ev_one]
      with z h1 h2 he
    have hl : loc 1 z.1 z.2 = 0 := by simp [loc, he]
    exact ⟨fun _ => abs_le.mpr (by constructor <;> linarith only [hl, h1, h2]), fun _ => h⟩
  · filter_upwards [eventually_lt p h, p.proj.eventually s.ev_one] with z hz he
    rw [he, map_one] at hz
    exact ⟨(h.ne' · |>.elim), (hz.ne' · |>.elim)⟩

private lemma eventually_pay (a : A) {x j : s.K} (hx : x ≠ 0)
    (hle : p.O.valuation x ≤ p.O.valuation j)
    (hlt : (∀ i, p.O.valuation (m.f a i) = 1) →
      (∃ t ∈ m.tests, t ≠ 0 ∧ p.O.valuation t ≠ 1) → p.O.valuation x < p.O.valuation j) :
    ∀ᶠ z in p.l.toFilter, m.Active c z.1 z.2 →
      loc x z.1 z.2 - ArithmeticJacobian.penalty z.2 (fun k => s.ev (m.f a k) z.1) ≤
        loc j z.1 z.2 - ArithmeticJacobian.step z.2 + 2 * c z.1 z.2.base := by
  have strict :
      ∀ᶠ z in p.l.toFilter, p.O.valuation x < p.O.valuation j →
        loc x z.1 z.2 + ArithmeticJacobian.step z.2 ≤ loc j z.1 z.2 := by
    by_cases h : p.O.valuation x < p.O.valuation j
    · filter_upwards [eventually_lt p h, p.proj.eventually (s.ev_ne_zero hx)] with z hz hx' _
      exact log_add_step_le hx' hz
    · simp only [h, IsEmpty.forall_iff, eventually_true]
  filter_upwards [eventually_loc_le p hc hx hle, strict,
    p.proj.eventually (tendsto_atTop.mp hc 0),
    m.tests.eventually_all.mpr (fun _ ht => eventually_unit p hc (m.nonzero ht))]
    with z coarse gap hc' units active
  have hc0 : 0 ≤ c z.1 z.2.base := hc' _
  unfold ArithmeticJacobian.penalty
  split
  case isFalse => linarith only [hc0, coarse]
  rename_i hf
  by_cases small : ArithmeticJacobian.step z.2 ≤ c z.1 z.2.base
  · linarith only [coarse, small]
  obtain ⟨t, ht, ht'⟩ := active.resolve_left small
  have h := gap (hlt (fun i => (units _ (m.mem_f a i)).2 (hf i))
    ⟨t, ht, m.nonzero ht, fun he => small (ht'.trans ((units t ht).1 he))⟩)
  linarith only [h, hc0]

lemma Menu.exists_comparison (hd : ValuativeDominationCriterion)
    [Fintype I] [DecidableEq I] [Finite A] :
    ∃ J : Finset s.K, (∀ j ∈ J, ∃ l, Generated m.x j l) ∧
      ∀ᶠ i in s.u, ∀ v : Place (s.F i), ∃ j ∈ J, ∀ a, m.Active c i v →
        loc m.scale i v + m.score i v a ≤ loc j i v - ArithmeticJacobian.step v + 2 * c i v.base := by
  classical
  let P j (z : s.Site) (a : A) := m.Active c z.1 z.2 →
    loc m.scale z.1 z.2 + m.score z.1 z.2 a ≤
      loc j z.1 z.2 - ArithmeticJacobian.step z.2 + 2 * c z.1 z.2.base
  let W : Set s.K := {j | ∃ l, Generated m.x j l}
  let f (B : Finset W) (z : s.Site) := ∃ j ∈ B, ∀ a, P j.val z a
  have mono : Monotone f := by
    rintro B B' h z ⟨j, hj, h'⟩
    exact ⟨j, h hj, h'⟩
  have spot (p : Spot s) : ∃ B, ∀ᶠ z in p.l.toFilter, f B z := by
    obtain ⟨j, l, gen, h⟩ := hd p.O p.rat m.x m.ℓ m.norm m.tests m.rational
    suffices ∀ᶠ z in p.l.toFilter, ∀ a, P j z a from
      ⟨{⟨j, l, gen⟩}, this.mono fun z hz => ⟨_, Finset.mem_singleton_self _, hz⟩⟩
    refine eventually_all.mpr fun a => ?_
    specialize h (m.f a) (m.mem_f a)
    rw [m.jac] at h
    have hx := mul_ne_zero (m.nonzero m.mem_scale) (m.nonzero (m.mem_J a))
    filter_upwards [eventually_pay m p hc a hx h.1 h.2,
      p.proj.eventually (s.ev_mul m.scale (m.J a)), p.proj.eventually (s.ev_ne_zero hx)]
      with z hz he hn active
    rw [score, ← add_sub_assoc]
    have heq := congrArg z.2.abv he
    rw [map_mul] at heq
    have hne := (mul_ne_zero_iff.mp (heq ▸ (z.2.abv.pos hn).ne'))
    rw [loc, ← Real.log_mul hne.1 hne.2, ← heq]
    exact hz active
  obtain ⟨B, hB⟩ := Spot.compact mono.directed_le spot
  refine ⟨B.image Subtype.val, ?_, ?_⟩
  · intro j hj
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hj
    exact w.property
  · filter_upwards [hB] with i hi v
    obtain ⟨w, hw, h⟩ := hi v
    exact ⟨_, Finset.mem_image_of_mem _ hw, h⟩

end Spot
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_PlaceSums
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Sums over places and scalar height.
Compare `OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mean_eq_sum`
(sums over subtype) and `OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_pos_logv` (over ℚ). -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type*} [Field K] [NumberField K]

lemma hasMean_log_one (x : K) :
    HasMean (fun v : Place K => Real.log (max (v.abv x) 1)) (height x) := by
  simpa only [map_one, div_one] using OAI.NumberTheory.ABC.hasMean_height_div x 1

lemma hasMean_of_support {S : Finset (Place K)} {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    HasMean f (∑ v ∈ S, v.weight * f v) := by
  constructor
  · rw [light_place]
    exact S.finite_toSet.subset fun v hv => by_contra fun hs => hv (h v hs)
  · rw [mean_place]
    exact finsum_eq_sum_of_support_subset _ fun v hv =>
      by_contra fun hs => hv (mul_eq_zero_of_right _ (h v hs))

lemma sum_le_hasMean {f : Place K → ℝ} {r : ℝ}
    (hf : HasMean f r) (h : ∀ v, 0 ≤ f v) (S : Finset (Place K)) :
    ∑ v ∈ S, v.weight * f v ≤ r := by
  rw [← hf.eq]
  rw [← hf.light.hasSum.tsum_eq]
  exact hf.light.hasSum.summable.sum_le_tsum S (fun v _ => mul_nonneg v.weight_pos.le (h v))

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SmallPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

lemma exists_slack (s : Stage) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : s.ι → Error, Tendsto c s.u atTop ∧ (∀ i, 0 ≤ c i) ∧
      ∀ᶠ i in s.u, ∑ᶠ p, c i p ≤ δ * s.H i := by
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atTop : Filter (Option Nat.Primes →₀ ℕ))
  let b (n : ℕ) : Error := Finsupp.mapRange Nat.cast Nat.cast_zero (a n)
  have hb : Tendsto b atTop atTop := tendsto_atTop.mpr fun C => by
    filter_upwards [tendsto_atTop.mp ha (Finsupp.mapRange Nat.ceil Nat.ceil_zero C)] with n hn p
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn p))
  let P i n := ∑ᶠ p, b n p ≤ δ * s.H i
  have hP n : ∀ᶠ i in s.u, P i n :=
    tendsto_atTop.mp (s.tends.const_mul_atTop hδ) _
  classical
  let k i := Nat.findGreatest (P i) ⌊s.H i⌋₊
  have hk : Tendsto k s.u atTop := tendsto_atTop.mpr fun n => by
    filter_upwards [tendsto_atTop.mp (tendsto_nat_floor_atTop.comp s.tends) n, hP n]
      with i h1 h2
    exact Nat.le_findGreatest h1 h2
  exact ⟨b ∘ k, hb.comp hk, fun i p => Nat.cast_nonneg _,
    (hP 0).mono fun i hi => Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hi⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AdmissibleSupport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An admissible set containing the relevant support

At sufficiently late stages, active places include any place where
some test is non-unit. We also make a place active when its step fits
in designated slack; since this slack grows pointwise, we exhaust any
fixed primes.

The total step over active places is of order at most our height
scale: step supported on non-units is controlled by heights as
usual, and the slack has total bounded by a given fraction of the
scale.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

variable {s : Stage} {I A : Type}

namespace Menu
variable (m : Menu s I A)

private lemma finite_active (c : s.ι → Error) (i : s.ι) : {v | m.Active c i v}.Finite := by
  have hp : ∀ᶠ v : Place (s.F i) in cofinite, 0 < ArithmeticJacobian.step v :=
    Place.eventually_iff_fin.mpr (Eventually.of_forall ArithmeticJacobian.step_fin_pos)
  have hc : ∀ᶠ v : Place (s.F i) in cofinite, c i v.base = 0 :=
    eventually_cofinite.mpr (Place.hasFiniteSupport_base (c i).hasFiniteSupport)
  have ht : ∀ᶠ v : Place (s.F i) in cofinite, ∀ t ∈ m.tests, loc t i v = 0 :=
    m.tests.eventually_all.mpr fun _ _ => Place.eventually_log _
  suffices ∀ᶠ v in cofinite, ¬ m.Active c i v by simpa using eventually_cofinite.mp this
  filter_upwards [hp, hc, ht] with v hp' hc' ht'
  rintro (h|⟨t, h, he⟩)
  · exact hp'.not_ge (h.trans hc'.le)
  · rw [ht' t h, abs_zero] at he
    exact hp'.not_ge he

private lemma exhaust {c : s.ι → Error} (hc : Tendsto c s.u atTop) (p) :
    ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.base = p → m.Active c i v := by
  let b (q : Option Nat.Primes) := q.elim 0 (fun p' => Real.log (p'.val : ℝ))
  filter_upwards [tendsto_atTop.mp hc (Finsupp.single p (b p))] with i hi v hv
  subst p
  refine Or.inl (le_trans ?_ (hi _))
  rw [Finsupp.single_eq_same]
  cases v with
  | inf _ => exact le_rfl
  | fin v =>
    exact (le_add_of_nonneg_left (ArithmeticJacobian.ram_nonneg _)).trans_eq
      (ArithmeticJacobian.ram_add_step v)

private lemma unit_outside (c : s.ι → Error) :
    ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ m.Active c i v →
      ∀ t ∈ m.tests, v.abv (s.ev t i) = 1 := by
  filter_upwards [m.tests.eventually_all.mpr (fun _ ht => s.ev_ne_zero (m.nonzero ht))]
    with i hi v hv t ht
  by_contra h
  refine hv (Or.inr ⟨t, ht, ?_⟩)
  cases v with
  | inf _ => exact abs_nonneg _
  | fin v =>
    exact (ArithmeticLimit.ticks_fin v _).le_abs_log (v.abv.pos (hi t ht)) h

private lemma abs_loc_bound (i) (t : s.K) (S : Finset (Place (s.F i))) :
    ∑ v ∈ S, v.weight * |loc t i v| ≤ 2 * height (s.ev t i) := by
  refine sum_le_hasMean ⟨?_, ArithmeticLimit.abs_log_sum _⟩ (fun v => abs_nonneg _) S
  rw [Gauge.light_place]
  simpa [Function.HasFiniteSupport, Function.support, loc] using
    Place.hasFiniteSupport_log (s.ev t i)

private lemma step_active (c : s.ι → Error) (i) (hc : 0 ≤ c i)
    (v) (hv : m.Active c i v) :
    ArithmeticJacobian.step v ≤ c i v.base + ∑ t ∈ m.tests, |loc t i v| := by
  rcases hv with h|⟨t, ht, h⟩
  · exact le_add_of_le_of_nonneg h (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  · exact le_add_of_nonneg_of_le (hc _) (h.trans (Finset.single_le_sum
      (f := fun t => |loc t i v|) (fun _ _ => abs_nonneg _) ht))

lemma exists_admissible_support {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : s.ι → Error) (S : ∀ i, Finset (Place (s.F i))),
      Tendsto c s.u atTop ∧ s.Admissible m.x S ∧
      (∀ i, ∀ v ∈ S i, m.Active c i v) ∧
      (∀ᶠ i in s.u, ∀ v ∉ S i, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1) ∧
      ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * c i v.base) ≤ δ * s.H i := by
  obtain ⟨c, hc, hn, htotal⟩ := exists_slack s hδ
  let S i := (m.finite_active c i).toFinset
  have mem i v : v ∈ S i ↔ m.Active c i v := Set.Finite.mem_toFinset _
  have outside : ∀ᶠ i in s.u, ∀ v ∉ S i, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1 := by
    simpa only [mem] using m.unit_outside c
  have slack : ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * c i v.base) ≤ δ * s.H i := by
    filter_upwards [htotal] with i hi
    exact (sum_le_hasMean (hasMean_base _ _) (fun v => hn i _) _).trans hi
  refine ⟨c, S, hc, ⟨?_, ?_, ?_⟩, fun i v => (mem i v).mp, outside, slack⟩
  · intro p
    simpa only [mem] using m.exhaust hc p
  · exact outside.mono fun _ h v hv k => (h v hv _ (m.mem_x k)).le
  choose C hC using s.ev_height
  refine ⟨δ + ∑ t ∈ m.tests, 2 * C t, ?_⟩
  filter_upwards [slack, m.tests.eventually_all.mpr (fun t _ => hC t)] with i hi hi'
  refine le_trans (Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (m.step_active c i (hn i) v ((mem i v).mp hv)) v.weight_pos.le)) ?_
  rw [add_mul, Finset.sum_mul]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  apply add_le_add hi
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  exact (abs_loc_bound ..).trans (by gcongr; exact hi' _ ht)

end Menu
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AlgebraicIndependence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic independence and generated transformations

An elementary `Move` on a generic tuple yields a generic tuple,
with nonzero determinant factor. In particular all `Generated` expressions
at such a tuple are nonzero.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function Polynomial

variable {I K : Type} [Field K] [CharZero K]
variable {x y : I → K} {i j : I} {d : K} {n : ℕ}

lemma mem_others (x : I → K) (h : j ≠ i) : x j ∈ others x i :=
  Algebra.subset_adjoin ⟨j, h, rfl⟩

lemma ne_rat (hx : AlgebraicIndependent ℚ x) (i : I) (a : ℚ) : x i ≠ (a : K) := by
  intro he
  exact hx.transcendental i (he.symm ▸ isAlgebraic_algebraMap a)

lemma transcendental_others (hx : AlgebraicIndependent ℚ x) (i : I) :
    Transcendental (others x i) (x i) :=
  ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hx).2

private lemma transcendental_eval (S : Subalgebra ℚ K) {z : K} (hz : Transcendental S z)
    {p : K[X]} (hd : 0 < p.natDegree) (hc : ∀ n, p.coeff n ∈ S) :
    Transcendental S (p.eval z) ∧ (derivative p).eval z ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q : S[X], q.map (algebraMap S K) = p :=
    (mem_map_range (algebraMap S K)).mpr (fun n ↦ ⟨⟨_, hc n⟩, rfl⟩)
  subst p
  have hqd : 0 < q.natDegree := hd.trans_le natDegree_map_le
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap]
  refine ⟨hz.aeval _ hqd.ne' ?_, fun he ↦ hz ⟨_, derivative_ne_zero.mpr hqd.ne', he⟩⟩
  rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
  exact ne_zero_of_natDegree_gt hqd

lemma Separated.ne_zero [Fintype I] (h : Separated x d) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  obtain ⟨c, rfl⟩ := h
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (sub_ne_zero.mpr (ne_rat hx i _))

variable [DecidableEq I]

lemma others_update (x : I → K) (i : I) (z : K) :
    others (update x i z) i = others x i :=
  congrArg (Algebra.adjoin ℚ) (Set.image_congr fun _ h ↦ update_of_ne h _ _)

lemma ai_update (hx : AlgebraicIndependent ℚ x) {z : K} (ht : Transcendental (others x i) z) :
    AlgebraicIndependent ℚ (update x i z) := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i] at hx ⊢
  constructor
  · have e : (fun j : {j // j ≠ i} ↦ update x i z j) = (fun j : {j // j ≠ i} ↦ x j) :=
      funext fun j ↦ update_of_ne j.prop _ _
    exact e.symm ▸ hx.1
  · rw [← others_update x i z] at ht
    rw [update_self]
    exact ht

private lemma ai_inv (hx : AlgebraicIndependent ℚ x) (i : I) :
    AlgebraicIndependent ℚ (update x i (x i)⁻¹) := by
  apply ai_update hx
  intro h
  apply transcendental_others hx i
  simpa only [inv_inv] using h.inv

private lemma ai_div (hx : AlgebraicIndependent ℚ x) (h : i ≠ j) :
    AlgebraicIndependent ℚ (update x j (x j / x i)) := by
  apply ai_update hx
  intro h'
  apply transcendental_others hx j
  have hi : IsAlgebraic (others x j) (x i) :=
    isAlgebraic_algebraMap (R := others x j) (A := K) ⟨_, mem_others x h⟩
  simpa only [div_mul_cancel₀ _ (hx.ne_zero _)] using h'.mul hi

lemma Move.ai (h : Move x y d n) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ y := by
  cases h with
  | reflect i a =>
    apply ai_update hx
    intro ht
    apply transcendental_others hx i
    have ha : IsAlgebraic (others x i) (2 * (a : K)) :=
      isAlgebraic_algebraMap (R := others x i) (A := K)
        ⟨_, mul_mem (ofNat_mem _ _) ((others x i).algebraMap_mem a)⟩
    simpa only [sub_sub_cancel] using ha.sub ht
  | invert i => exact ai_inv hx i
  | pair i j hij =>
    rw [update_comm hij]
    simpa only [update_of_ne hij] using ai_inv (ai_div hx hij) i
  | monic i p hm hd hc =>
    exact ai_update hx (transcendental_eval _ (transcendental_others hx i) (by omega) hc).1

lemma Move.ne_zero (h : Move x y d n) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  cases h with
  | reflect => exact neg_ne_zero.mpr one_ne_zero
  | invert i | pair i =>
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ (hx.ne_zero i))
  | monic i p hm hd hc =>
    exact (transcendental_eval _ (transcendental_others hx i) (by omega) hc).2

lemma Generated.ne_zero [Fintype I] {l : Multiset ℕ} (h : Generated x d l) (hx : AlgebraicIndependent ℚ x) :
    d ≠ 0 := by
  induction h with
  | sep hs => exact hs.ne_zero hx
  | step m _ ih => exact mul_ne_zero (m.ne_zero hx) (ih (m.ai hx))

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AsymptoticJointRadical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint-radical bound in the asymptotic setting

No exceptional set issue: algebraic independence ensures
that the fixed polynomial is eventually nonzero.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Filter OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} [Fintype ι] {s : Stage} {z : ι → s.K}

private lemma avoids (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, (∀ i, s.ev (z i) t ≠ 0) ∧ (∀ i, s.ev (z i) t ≠ 1) := by
  refine (eventually_all.mpr (fun i => s.ev_ne_zero (hz.ne_zero i))).and
    (eventually_all.mpr fun i => ?_)
  have h : z i ≠ 1 := by simpa using ne_rat hz i 1
  filter_upwards [s.ev_ne_zero (sub_ne_zero.mpr h), s.ev_sub (z i) 1, s.ev_one]
    with t ht ht' ht''
  rwa [ht', ht'', sub_ne_zero] at ht

lemma eventually_light (hz : AlgebraicIndependent ℚ z) :
    ∀ᶠ t in s.u, Gauge.Light (LinearForms.jointRad (fun i => s.ev (z i) t)) :=
  (avoids hz).mono fun _ ht => LinearForms.light_jointRad ht.1 ht.2

private lemma scale_bound (z : ι → s.K) :
    ∃ A, 0 < A ∧ ∀ᶠ t in s.u, (∑ i, height (s.ev (z i) t)) ≤ A * s.H t := by
  choose c hc using fun i => s.ev_height (z i)
  refine ⟨max 1 (∑ i, c i), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [eventually_all.mpr hc, s.tends.eventually (eventually_ge_atTop 0)] with t ht ht'
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ht'

lemma joint_bound (hj : LinearForms.JointRadicalBound) (hc : NegligibleFieldCost s.u s.H s.F)
    (hz : AlgebraicIndependent ℚ z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in s.u, (∑ i, height (s.ev (z i) t)) ≤
      Gauge.mean (LinearForms.jointRad (fun i => s.ev (z i) t)) + ε * s.H t := by
  obtain ⟨A, hA, hscale⟩ := scale_bound z
  let η := (ε / 2) / A
  have hη : 0 < η := div_pos (half_pos hε) hA
  obtain ⟨P, hP, hj⟩ := hj ι η hη
  choose! C hC using hj
  have hzP : MvPolynomial.aeval z P ≠ 0 :=
    fun he => hP (hz (he.trans (map_zero _).symm))
  obtain ⟨u, hu, hc⟩ := hc
  filter_upwards [hc (fun r => C r / (ε / 2)), avoids hz, s.ev_ne_zero hzP, s.ev_aeval_mv z P,
    hscale] with t ht ht0 htP he hb
  rw [he] at htP
  have h := hC (u t) (hu t) (s.F t) _ htP ht0.1 ht0.2
  have hg := mul_le_mul_of_nonneg_left hb hη.le
  rw [← mul_assoc, show η * A = ε / 2 from div_mul_cancel₀ _ hA.ne'] at hg
  rw [div_mul_eq_mul_div, div_le_iff₀' (half_pos hε)] at ht
  linarith only [h, hg, ht]

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_BelyiChangeOfVariables
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated expressions: change of variables by Belyi polynomial

Compare the proof of the separated case in Main (l.3189ff).
Given finitely many translated charts of a generic tuple, take a
Belyi map per-variable (we even use the same polynomial `R`),
sending all the translation marks into `{0,1}`. Get a new tuple
`z` for use with the joint-radical bound. Pull back the entire
`{0,1}` fiber (polynomial `E`), and set `e = ∏ i, E(x i)`.
As a function of `x`, this is akin to the section cutting out
the marked divisor after enlarging the marks.

Record how the pullback factor interacts with valuations: `j * e`
is controlled by the local height of `z`; where all the `x` are
integral, `e` earns a gain if the joint radical incurs a cost.
These comparisons replace some of Main's height counting
and are statements over value groups rather than ℝ.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Polynomial

variable {K I : Type} [Field K] [CharZero K] [Fintype I]

section
variable (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
include hQ

private lemma small {x : K} (hx : O.valuation x ≤ 1) (R : ℚ[X]) :
    O.valuation (aeval x R) ≤ 1 := by
  rw [O.valuation_le_one_iff] at *
  let A : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hQ }
  have h : Algebra.adjoin ℚ ({x} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  exact h (aeval_mem_adjoin_singleton ℚ x)

private lemma divides {x : K} (hx : O.valuation x ≤ 1)
    {E P : ℚ[X]} (hE : O.valuation (aeval x E) = 1)
    {n : ℕ} (hd : P ∣ E ^ n) : O.valuation (aeval x P) = 1 := by
  apply le_antisymm (small O hQ hx P)
  obtain ⟨Q, hQ'⟩ := hd
  calc
    _ = O.valuation (aeval x (E ^ n)) := by rw [map_pow, map_pow, hE, one_pow]
    _ ≤ O.valuation (aeval x P) := by
        rw [hQ', map_mul, map_mul]
        exact mul_le_of_le_one_right' (small O hQ hx Q)

private lemma single {x : K} {a : ℚ} (hx : x ≠ (a : K))
    {R E : ℚ[X]} (hR : 0 < R.natDegree) (hE : E.natDegree = R.natDegree + 1)
    (ha : E.IsRoot a) :
    O.valuation ((x - a)⁻¹ * aeval x E) ≤
      if 1 < O.valuation x then O.valuation (aeval x R) else 1 := by
  obtain ⟨Q, h⟩ := dvd_iff_isRoot.mpr ha
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (h ▸ he)
  have hd : Q.natDegree = R.natDegree := by
    rw [h, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hE
    omega
  rw [h, map_mul (aeval x), map_sub, aeval_X, aeval_C, show algebraMap ℚ K a = a from rfl,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hx)]
  split_ifs with hx'
  · have : O.valuation.IsTrivialOn ℚ :=
      .of_le_one _ (fun a => (O.valuation_le_one_iff _).mpr (hQ a))
    simp only
      [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx' hq,
       valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx'
         (ne_zero_of_natDegree_gt hR),
       hd, le_rfl]
  · exact small O hQ (not_lt.mp hx') Q

end

/-- The change of variables for any finite set of separated expressions. -/
theorem exists_linkage {x : I → K} (hx : AlgebraicIndependent ℚ x)
    {J : Finset K} (hs : ∀ j ∈ J, Separated x j) :
    ∃ z e, Linkage x J z e := by
  classical
  choose a ha using fun j : J => hs j.val j.property
  let S := Finset.univ.image (fun p : J × I =>
    algebraMap ℚ (AlgebraicClosure ℚ) (a p.1 p.2))
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨R, E, hR, hE, -, hd, hS⟩ := exists_belyi S
  have hr (j : J) (i : I) : E.IsRoot (a j i) := by
    have := hS _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
    rw [aeval_algebraMap_apply, map_eq_zero] at this
    exact this
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hRt : Transcendental ℚ R := by
    apply R.transcendental hR.ne'
    rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt hR
  refine ⟨fun i => aeval (x i) R, ∏ i, aeval (x i) E, ?_, fun j hj => (hs j hj).ne_zero hx,
    hx.polynomial_aeval_of_transcendental (fun _ => hRt), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ h => hx.transcendental i ⟨E, he, h⟩
  · intro O hQ
    refine ⟨Finset.univ.filter (fun i => 1 < O.valuation (x i)), fun j hj => ?_⟩
    have hj' : j = _ := ha ⟨j, hj⟩
    rw [hj', ← Finset.prod_mul_distrib, map_prod, map_prod, Finset.prod_filter]
    exact Finset.prod_le_prod' fun i _ => single O hQ (ne_rat hx _ _) hR hE (hr _ _)
  · intro O hQ hv
    rw [map_prod]
    have h1 := fun i (_ : i ∈ Finset.univ) => small O hQ (hv i) E
    rcases (Finset.prod_le_one' h1).lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h.le, fun i => ?_⟩
    have he' := (Finset.prod_eq_one_iff_of_le_one' h1).mp h i (Finset.mem_univ i)
    refine ⟨divides O hQ (hv i) he' (dvd_trans (dvd_mul_right ..) hd), ?_⟩
    rw [O.valuation.map_sub_swap, ← map_one (aeval (R := ℚ) (x i)), ← map_sub]
    exact divides O hQ (hv i) he' (dvd_trans (dvd_mul_left ..) hd)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_CoordinateChanges
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating transformations

Main (lines 3262ff), with some generator restriction as in `Generated`.
Realizing shears and other transformations by sequences of moves of bounded level,
tracking the determinant factors needed for generated chart expressions.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function Polynomial

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
variable {x y z : I → K} {i j : I} {d : K} {m n : ℕ}

lemma Move.link (h : Move x y d n) : Link n x y d :=
  .move h le_rfl

lemma Link.mono (h : Link m x y d) (le : m ≤ n) : Link n x y d := by
  induction h with
  | refl => exact .refl _
  | move h le' => exact .move h (le'.trans le)
  | trans _ _ ih jh => exact .trans ih jh

lemma Link.ai (h : Link n x y d) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ y := by
  induction h with
  | refl => exact hx
  | move h => exact h.ai hx
  | trans _ _ ih jh => exact jh (ih hx)

lemma Link.ne_zero (h : Link n x y d) (hx : AlgebraicIndependent ℚ x) : d ≠ 0 := by
  induction h with
  | refl => exact one_ne_zero
  | move h => exact h.ne_zero hx
  | trans h _ ih jh => exact mul_ne_zero (ih hx) (jh (h.ai hx))

lemma Link.gen [Fintype I] (h : Link n x y d) {j : K} {l : Multiset ℕ} (hy : Generated y j l) :
    ∃ k : Multiset ℕ, (∀ i ∈ k, i ≤ n) ∧ Generated x (d * j) (k + l) := by
  induction h generalizing j l with
  | refl => exact ⟨0, by simp, by simpa⟩
  | @move m _ _ _ h le =>
    exact ⟨{m}, by simpa, by simpa using Generated.step h hy⟩
  | trans _ _ ih jh =>
    obtain ⟨k₂, le₂, h₂⟩ := jh hy
    obtain ⟨k₁, le₁, h₁⟩ := ih h₂
    refine ⟨k₁ + k₂, fun i hi ↦ ?_, by rwa [add_assoc, mul_assoc]⟩
    exact (Multiset.mem_add.mp hi).elim (le₁ i) (le₂ i)

lemma link_add_rat (x : I → K) (i : I) (a : ℚ) :
    Link 1 x (update x i (x i + a)) 1 := by
  have h := (Move.reflect (x := x) i 0).link.trans (Move.reflect i (a / 2)).link
  simpa [mul_div_cancel₀, add_comm] using h

lemma link_div (hx : AlgebraicIndependent ℚ x) (hne : i ≠ j) :
    Link 1 x (update x i (x i / x j)) (x j)⁻¹ := by
  have e : (-1 / x j ^ 3) * (-1 / (x j)⁻¹ ^ 2) = (x j)⁻¹ := by
    field_simp [hx.ne_zero]
  have h := (Move.pair (x := x) j i hne.symm).link.trans (Move.invert j).link
  simpa only [update_of_ne hne.symm, update_self, inv_inv, update_comm hne, update_idem,
    update_eq_self, e] using h

lemma link_mul (hx : AlgebraicIndependent ℚ x) (hne : i ≠ j) :
    Link 1 x (update x i (x i * x j)) (x j) := by
  have e : (-1 / x j ^ 2) * (-1 / (x j)⁻¹ ^ 3) = x j := by
    field_simp [hx.ne_zero]
  have h := (Move.invert (x := x) j).link.trans (Move.pair j i hne.symm).link
  simpa only [update_of_ne hne, update_self, div_inv_eq_mul, inv_inv, update_idem, update_eq_self,
    e] using h

lemma link_mul_sub (hne : i ≠ j) (c : ℚ) (hx : AlgebraicIndependent ℚ x) :
    Link 1 x (update x i (x i * (x j - c))) (x j - c) := by
  have h := link_add_rat x j (-c)
  have h' := (h.trans (link_mul (h.ai hx) hne)).trans (link_add_rat _ j c)
  simpa [update_of_ne, hne, hne.symm, update_comm hne, sub_eq_add_neg] using h'

/-- A polynomial shear can be built at level one. In the induction,
to multiply the shear parameter by another variable, conjugate by
division by that variable. -/
lemma link_shear (hx : AlgebraicIndependent ℚ x) {r : K} (hr : r ∈ others x i) :
    Link 1 x (update x i (x i + r)) 1 := by
  let rest (x : I → K) (j : {j // j ≠ i}) := x j
  have rest_u (x : I → K) (t : K) : rest (update x i t) = rest x :=
    funext fun j ↦ update_of_ne j.prop _ _
  rw [others, Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at hr
  replace hr : ∃ p, MvPolynomial.aeval (R := ℚ) (rest x) p = r := hr
  obtain ⟨p, rfl⟩ := hr
  induction p using MvPolynomial.induction_on generalizing x with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact link_add_rat x i c
  | add p q ih jh =>
    have h := ih hx
    simpa only [map_add, rest_u, update_self, add_assoc, one_mul, update_idem] using
      h.trans (jh (h.ai hx))
  | mul_X p j ih =>
    have h := link_div hx j.prop.symm
    have h' := h.trans (ih (h.ai hx))
    rw [map_mul, MvPolynomial.aeval_X]
    simpa only [rest_u, update_self, update_of_ne j.prop, update_idem, mul_one,
      inv_mul_cancel₀ (hx.ne_zero j), add_mul, div_mul_cancel₀ _ (hx.ne_zero j)] using
      h'.trans (link_mul (h'.ai hx) j.prop.symm)

lemma link_monic (hx : AlgebraicIndependent ℚ x) (i : I) (p : K[X])
    (hm : p.Monic) (hd : 1 ≤ p.natDegree) (hc : ∀ n, p.coeff n ∈ others x i) :
    Link p.natDegree x (update x i (p.eval (x i))) ((derivative p).eval (x i)) := by
  rcases hd.eq_or_lt with he | he
  · rw [← he, hm.eq_X_add_C he.symm]
    simpa using link_shear hx (hc 0)
  · exact (Move.monic i p hm he hc).link

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_CriticalValues
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Critical

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra R K]
  {O : ValuationSubring K}

section

variable [IsAlgClosed K] (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
  {p : R[X]} {x y : K}
  (h : ∀ z : K, aeval z p.derivative = 0 → O.valuation (x - y) ≤ O.valuation (x - z))
include hv h

private lemma coeff_le (i : ℕ) :
    O.valuation ((taylor y (p.map (algebraMap R K))).coeff (i + 1) * (x - y) ^ i) ≤
      O.valuation (aeval x p.derivative) := by
  let q := (taylor y (p.map (algebraMap R K))).derivative
  have he (z) : q.eval z = aeval (y + z) p.derivative := by
    unfold q
    rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, derivative_map, ← taylor_apply, taylor_eval,
      eval_map_algebraMap, add_comm z y]
  have hd z (hz : q.eval z = 0) : O.valuation (x - y) ≤ O.valuation (x - y - z) := by
    rw [he] at hz
    rw [sub_sub]
    exact h _ hz
  have := OAI.NumberTheory.Vojta.Geometry.Dlog.IsLog.coeff_bound q _ hd i
  rwa [coeff_derivative, mul_right_comm, map_mul, hv, mul_one, he, add_sub_cancel] at this

/-- Mean-value bound provided there are no critical points closer than `y` to `x`. -/
private lemma mean :
    O.valuation (aeval x p - aeval y p) ≤
      O.valuation (aeval x p.derivative) * O.valuation (x - y) := by
  rw [← eval_map_algebraMap p x, ← taylor_eval_sub y, eval_eq_sum_range,
    Finset.sum_range_succ', pow_zero, mul_one, taylor_coeff_zero, eval_map_algebraMap,
    add_sub_cancel_right]
  refine O.valuation.map_sum_le fun i _ => ?_
  rw [pow_succ, ← mul_assoc, map_mul]
  exact mul_le_mul' (coeff_le hv h i) le_rfl

end

private lemma monic_derivative [Algebra ℚ R] [Nontrivial R] {p : R[X]}
    (hm : p.Monic) (hn : 0 < p.natDegree) :
    ∃ q : R[X], q.Monic ∧ q.natDegree = p.natDegree - 1 ∧
      ∀ z : K, aeval z q = 0 ↔ aeval z p.derivative = 0 := by
  let c := algebraMap ℚ R (p.natDegree : ℚ)⁻¹
  have hc : c * p.natDegree = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀, map_one]
    exact Nat.cast_ne_zero.mpr hn.ne'
  have h : (C c * p.derivative).IsMonicOfDegree (p.natDegree - 1) := by
    rw [isMonicOfDegree_iff]
    refine ⟨(natDegree_C_mul_le ..).trans (natDegree_derivative_le _), ?_⟩
    rw [coeff_C_mul, coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hn,
      hm.coeff_natDegree, one_mul, hc]
  refine ⟨_, h.monic, h.natDegree_eq, fun z => ?_⟩
  rw [map_mul, aeval_C, mul_eq_zero, or_iff_right]
  exact ((IsUnit.of_mul_eq_one _ hc).map _).ne_zero

/-- A polynomial capturing images under `p` of roots of `q`. We use charpoly of
multiplication by `p` in `R[X]/q`; only need root inclusion, not multiplicities. -/
private lemma exists_image_poly [Nontrivial R] (p : R[X]) {q : R[X]} (hm : q.Monic) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = q.natDegree ∧
      ∀ z : K, aeval z q = 0 → aeval (aeval z p) g = 0 := by
  have := hm.free_adjoinRoot
  have := hm.finite_adjoinRoot
  refine ⟨_, (Algebra.lmul R _ (AdjoinRoot.mk q p)).charpoly_monic, ?_, fun z hz => ?_⟩
  · rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis' hm).finrank,
      AdjoinRoot.powerBasis'_dim]
  · let f := AdjoinRoot.liftAlgHom q (Algebra.ofId R K) z hz
    have he : f (AdjoinRoot.mk q p) = aeval z p := AdjoinRoot.liftAlgHom_mk ..
    rw [← he, aeval_algHom_apply, Algebra.aeval_self_charpoly_lmul, map_zero]

section

variable [Algebra ℚ R] [Nontrivial R]
  (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
include hv

/-- Near-root lemma variant with an open-ball threshold. Descend through normalized
derivatives as long as the next derivative also has a root in this ball. At the last
step apply `mean`. -/
private lemma near_root [IsAlgClosed K] {p : R[X]} (hm : p.Monic)
    {x y a : K} (hy : aeval y p = 0)
    (hlt : O.valuation (x - y) < O.valuation a) :
    ∃ q : R[X], q.Monic ∧ 0 < q.natDegree ∧ q.natDegree ≤ p.natDegree ∧
      O.valuation (aeval x q) < O.valuation (aeval x q.derivative * a) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p y with
  | h n ih =>
    have hpos : 0 < p.natDegree := hm.natDegree_pos.mpr (by rintro rfl; simp at hy)
    by_cases h : ∀ z : K, aeval z p.derivative = 0 → O.valuation a ≤ O.valuation (x - z)
    · have hnz : aeval x p.derivative ≠ 0 := by
        intro he
        have := hlt.trans_le (h x he)
        simp at this
      refine ⟨p, hm, hpos, hn.le, ?_⟩
      have := mean hv (x := x) (y := y) (fun z hz => hlt.le.trans (h z hz))
      rw [hy, sub_zero] at this
      rw [map_mul]
      exact this.trans_lt (mul_lt_mul_of_pos_left hlt (O.valuation.pos_iff.mpr hnz))
    · push Not at h
      obtain ⟨z, hz, hxz⟩ := h
      obtain ⟨q, hq, hqn, hqr⟩ := monic_derivative (K := K) hm hpos
      have hd : q.natDegree < n := by omega
      obtain ⟨r, hr, hrpos, hrle, hrlt⟩ := ih _ hd hq ((hqr z).mpr hz) hxz rfl
      exact ⟨r, hr, hrpos, hrle.trans hd.le, hrlt⟩

private lemma closed [IsAlgClosed K]
    {p : R[X]} (hm : p.Monic) (hn : 2 ≤ p.natDegree) {x : K}
    (hnz : aeval x p.derivative ≠ 0) (hlt : O.valuation (aeval x p.derivative) < 1) :
    ∃ g : R[X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < p.natDegree ∧
      O.valuation (aeval (aeval x p) g) <
        O.valuation (aeval (aeval x p) g.derivative * aeval x p.derivative) := by
  obtain ⟨q, hq, hqn, hqr⟩ := monic_derivative (K := K) hm (by omega)
  -- Nearest critical point.
  have hne : q.aroots K ≠ 0 := by
    rw [← Multiset.card_pos, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      hq.natDegree_map]
    omega
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (fun z => O.valuation (x - z)) hne
  have h z (hz : aeval z p.derivative = 0) :
      O.valuation (x - y) ≤ O.valuation (x - z) :=
    hmin _ (mem_aroots'.mpr ⟨(hq.map _).ne_zero, (hqr _).mpr hz⟩)
  -- The leading-coefficient instance gives |x-y| < 1; `mean` gives stricter
  -- proximity of y's critical value than the derivative threshold at x.
  have hs : O.valuation (x - y) < 1 := by
    have hc := coeff_le hv h (p.natDegree - 1)
    rw [Nat.sub_add_cancel (by omega), ← hm.natDegree_map (algebraMap R K),
      coeff_taylor_natDegree, (hm.map _).leadingCoeff, one_mul, map_pow] at hc
    exact lt_of_not_ge fun hs => (hc.trans_lt hlt).not_ge (one_le_pow₀ hs)
  have hnear := (mean hv h).trans_lt (mul_lt_of_lt_one_right (O.valuation.pos_iff.mpr hnz) hs)
  -- Descend from a polynomial capturing critical values.
  obtain ⟨r, hr, hrn, hrr⟩ := exists_image_poly (K := K) p hq
  obtain ⟨g, hg, hgpos, hgle, hglt⟩ := near_root hv hr (hrr y (mem_aroots'.mp hy).2) hnear
  exact ⟨g, hg, hgpos, by omega, hglt⟩

end

/-- Suppose `p` is monic over a ℚ-algebra, and evaluate in a valued field where
positive integers have value one. If the derivative is small but nonzero, some
lower-degree monic polynomial provides a gain: its logarithmic derivative at
`p(x)`, multiplied by `p'(x)`, has value > 1 (formulated after clearing denominators,
so also allowing the lower-degree polynomial to have a simple zero there).
-/
theorem exists_monic_lower_degree [Algebra ℚ R]
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    {p : R[X]} (hm : p.Monic) (hn : 2 ≤ p.natDegree) {x : K}
    (hnz : aeval x p.derivative ≠ 0) (hlt : O.valuation (aeval x p.derivative) < 1) :
    ∃ g : R[X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < p.natDegree ∧
      O.valuation (aeval (aeval x p) g) <
        O.valuation (aeval (aeval x p) g.derivative * aeval x p.derivative) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  -- Extend to the algebraic closure.
  let f := IsScalarTower.toAlgHom R K (AlgebraicClosure K)
  obtain ⟨w, hw⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension f.toRingHom O
  have he : O.valuation.IsEquiv (w.valuation.comap f.toRingHom) := by
    refine Valuation.isEquiv_iff_val_le_one.mpr fun {z} => ?_
    rw [Valuation.comap_apply, w.valuation_le_one_iff, O.valuation_le_one_iff, ← hw]
    exact ValuationSubring.mem_comap
  have hv' (i : ℕ) : w.valuation ((i : AlgebraicClosure K) + 1) = 1 := by
    simpa only [Valuation.comap_apply, map_add, map_natCast, map_one] using
      he.eq_one_iff_eq_one.mp (hv i)
  have hnz' : aeval (f x) p.derivative ≠ 0 := by
    rwa [aeval_algHom_apply, _root_.map_ne_zero]
  have hlt' : w.valuation (aeval (f x) p.derivative) < 1 := by
    rw [aeval_algHom_apply]
    exact he.lt_one_iff_lt_one.mp hlt
  obtain ⟨g, hg, hgpos, hgn, hglt⟩ := closed hv' hm hn hnz' hlt'
  refine ⟨g, hg, hgpos, hgn, he.lt_iff_lt.mpr ?_⟩
  simp only [aeval_algHom_apply f, ← map_mul f] at hglt
  exact hglt

end OAI.NumberTheory.Vojta.Unbounded.Switch.Critical
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ProjectiveLineSpecialization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specialization at a point of the projective line

For switching logarithmic Jacobians (Main §"Interpolating logarithmic Jacobians"),
we work over an ultraproduct-type field and present rational functions by their
values (up to even cocountable equivalence). To specify behavior at a switch state
or at infinity, we only need a presentation by a quotient in a local parameter;
having the actual polynomials to hand will also be useful to estimate precisions.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Filter

variable {K : Type*} [Field K]

namespace Specializes

variable {z : Option K} {f g : K → K} {x y : K}

private theorem injective_coord (z : Option K) : Function.Injective (coord z) := by
  cases z with
  | none => exact inv_injective
  | some z => exact fun _ _ => sub_left_inj.mp

private theorem eventually_eval_ne (p : K[X]) (hp : p.eval 0 ≠ 0) :
    ∀ᶠ t in cocountable, p.eval (coord z t) ≠ 0 := by
  have h : p ≠ 0 := by rintro rfl; simp at hp
  exact ((Polynomial.finite_setOfPred_isRoot h).preimage
    (injective_coord z).injOn).compl_mem_cocardinal

theorem congr (h : Specializes z f x) (hf : f =ᶠ[cocountable] g) :
    Specializes z g x := by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := h
  refine ⟨p, q, h₁, h₂, ?_⟩
  filter_upwards [hf, h₃] with _ h h'
  rwa [← h]

theorem eventually_ne (h : Specializes z f x) (hx : x ≠ 0) :
    ∀ᶠ t in cocountable, f t ≠ 0 := by
  obtain ⟨p, q, hp, -, h⟩ := h
  filter_upwards [h, eventually_eval_ne (z := z) p (hp.trans_ne hx)] with _ h h₁
  rw [← h] at h₁
  exact left_ne_zero_of_mul h₁

theorem const (x : K) : Specializes z (fun _ => x) x :=
  ⟨C x, 1, by simp⟩

theorem id (z : K) : Specializes (some z) (fun t => t) z :=
  ⟨X + C z, 1, by simp [coord]⟩

theorem recip : Specializes none (fun t : K => t⁻¹) 0 :=
  ⟨X, 1, by simp [coord]⟩

theorem neg (h : Specializes z f x) : Specializes z (fun t => -f t) (-x) := by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := h
  exact ⟨-p, q, by rw [eval_neg, h₁], h₂,
    h₃.mono (fun _ h => by rw [neg_mul, h, eval_neg])⟩

theorem add (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t + g t) (x + y) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨r, s, hr, hs, h'⟩ := hg
  refine ⟨p * s + r * q, q * s, by simp [hp, hr, hq, hs], by simp [hq, hs], ?_⟩
  filter_upwards [h, h'] with _ h h'
  rw [eval_add, eval_mul, eval_mul, eval_mul, ← h, ← h', add_mul, mul_assoc, mul_assoc,
    mul_comm (q.eval _)]

theorem sub (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t - g t) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Specializes z f x) (hg : Specializes z g y) :
    Specializes z (fun t => f t * g t) (x * y) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨r, s, hr, hs, h'⟩ := hg
  refine ⟨p * r, q * s, by simp [hp, hr], by simp [hq, hs], ?_⟩
  filter_upwards [h, h'] with _ h h'
  rw [eval_mul, eval_mul, ← h, ← h', mul_mul_mul_comm]

theorem inv (h : Specializes z f x) (hx : x ≠ 0) :
    Specializes z (fun t => (f t)⁻¹) x⁻¹ := by
  have hne := h.eventually_ne hx
  obtain ⟨p, q, hp, hq, h⟩ := h
  refine ⟨q * C x⁻¹, p * C x⁻¹, by simp [hq], by simp [hp, hx], ?_⟩
  filter_upwards [h, hne] with _ h hne
  rw [eval_mul, eval_mul, ← h, mul_assoc, inv_mul_cancel_left₀ hne]

theorem div (hf : Specializes z f x) (hg : Specializes z g y) (hy : y ≠ 0) :
    Specializes z (fun t => f t / g t) (x / y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hy)

theorem pow (hf : Specializes z f x) (n : ℕ) : Specializes z (fun t => f t ^ n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

end Specializes
end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_DominantFiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dominance using one fiber

Suppose that `y` represents a tuple of rational functions of a parameter `t` that
specialize at 0 to an algebraically independent tuple. Then the value `y(t)` with
`t` appended is still algebraically independent for generic (cocountable) `t`.
This is used in the switches argument to transfer to the situation after a switch.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter MvPolynomial

variable {I K : Type} [Field K] [CharZero K]

lemma Specializes.mvaeval {y : K → I → K} {x : I → K} {z : Option K}
    (h : ∀ i, Specializes z (fun t => y t i) (x i)) (p : MvPolynomial I ℚ) :
    Specializes z (fun t => aeval (y t) p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact .const _
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p i ih =>
    simp only [map_mul, aeval_X]
    exact ih.mul (h i)

lemma eval_extend_zero (x : I → K) (p : MvPolynomial (Option I) ℚ) :
    aeval (extend x 0) p = aeval x ((optionEquivLeft ℚ I p).eval 0) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [optionEquivLeft_C]
  | add p q ih jh => simp [ih, jh]
  | mul_X p i ih => cases i <;> simp [ih, optionEquivLeft_X_none, optionEquivLeft_X_some]

variable {x : I → K}

lemma factor (hx : AlgebraicIndependent ℚ x)
    {p : MvPolynomial (Option I) ℚ} (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : _), p = X none ^ n * q ∧ aeval (extend x 0) q ≠ 0 := by
  obtain ⟨q, hpq, hq⟩ :=
    (optionEquivLeft ℚ I p).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
      (by simpa using hp) 0
  rw [map_zero, sub_zero] at hpq
  refine ⟨(optionEquivLeft ℚ I p).rootMultiplicity 0, (optionEquivLeft ℚ I).symm q, ?_, ?_⟩
  · apply (optionEquivLeft ℚ I).injective
    rw [map_mul, map_pow, optionEquivLeft_X_none, AlgEquiv.apply_symm_apply]
    exact hpq
  · rw [eval_extend_zero, AlgEquiv.apply_symm_apply]
    exact mt (algebraicIndependent_iff.mp hx _) (mt Polynomial.dvd_iff_isRoot.mpr hq)

theorem eventually_algebraicIndependent [Countable I] (hx : AlgebraicIndependent ℚ x)
    {y : K → I → K} (hy : ∀ i, Specializes (some 0) (fun t => y t i) (x i)) :
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend (y t) t) := by
  have : Countable (MvPolynomial (Option I) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  have : CountableInterFilter (cocountable : Filter K) :=
    cardinalInterFilter_aleph_one_iff.mp inferInstance
  simp only [algebraicIndependent_iff]
  rw [eventually_countable_forall]
  intro p
  by_cases hp : p = 0
  · exact Eventually.of_forall fun _ _ => hp
  obtain ⟨n, q, rfl, hq⟩ := factor hx hp
  have h (i) : Specializes (some 0) (fun t => extend (y t) t i) (extend x 0 i) := by
    cases i
    · exact .id _
    · exact hy _
  filter_upwards [(Specializes.mvaeval h q).eventually_ne hq, eventually_cocardinal_ne 0]
    with t hqt ht
  rw [map_mul, map_pow, aeval_X]
  exact fun h => (mul_ne_zero (pow_ne_zero _ ht) hqt h).elim

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ElementaryInterpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Unbounded.Switch.extend_none _root_.OAI.NumberTheory.Vojta.Unbounded.Switch.extend_some
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation for level one

Main lines 3484ff. We use reflections and changes of affine chart
(in one or two variables), and interpolate them together by
one formula with a distinguished principal coordinate.

* We choose split interpolation multipliers `mult` so that we
  need only linear shifts as auxiliaries, even in the parameter slot.
* At a new place we seek shifts $c_k$ of the new coordinates such that
  each $|y_k-c_k|$ is at most the size of the corresponding
  factor of $\Delta$, with some strict inequality. For the
  main coordinate use fixed-point shifts as in Main
  (we use such a shift also when only the spatial denominator degenerates).
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

namespace ElementaryInterpolation

noncomputable section

open Function Filter

variable {I K : Type} [Field K] [CharZero K]

/-! ## Split multipliers -/

open OAI.NumberTheory.Vojta.Unbounded.Switch.Specializes

omit [CharZero K] in
private lemma ratio_here (s : K) (a b : ℚ) (h : s - b ≠ 0) :
    Specializes (some s) (ratio a b) (ratio a b s) :=
  ((Specializes.id s).sub (Specializes.const _)).div
    ((Specializes.id s).sub (Specializes.const _)) h

omit [CharZero K] in
lemma ratio_infty (a b : ℚ) : Specializes none (ratio a b) (1 : K) := by
  have root (x : K) : Specializes none (fun t ↦ 1 - x * t⁻¹) 1 := by
    simpa using (Specializes.const 1).sub ((Specializes.const x).mul recip)
  have h := (root a).div (root b) one_ne_zero
  rw [div_one] at h
  apply h.congr
  have ht : ∀ᶠ t : K in cocountable, t ≠ 0 :=
    (Set.finite_singleton 0).compl_mem_cocardinal
  filter_upwards [ht] with t ht
  unfold ratio
  rw [← mul_inv_cancel₀ ht, ← sub_mul, ← sub_mul, mul_div_mul_right _ _ (inv_ne_zero ht)]

private lemma endpoints_mult (a : Bool) : Endpoints a (mult a) (1 : K) (-1) := by
  have here (t : K) (ht : t = 0 ∨ t = 1) :
      Specializes (some t) (mult a) (mult a t) := by
    cases a
    · exact (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num)).mul
        (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num))
    · exact ((ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num)).mul
        (ratio_here t _ _ (by rcases ht with rfl | rfl <;> norm_num))).neg
  refine ⟨?_, ?_, ?_⟩
  · have e : mult a (0 : K) = 1 := by cases a <;> norm_num [mult, ratio]
    simpa only [e] using here 0 (.inl rfl)
  · have e : mult a (1 : K) = -1 := by cases a <;> norm_num [mult, ratio]
    simpa only [e] using here 1 (.inr rfl)
  · rw [show (if a then (-1 : K) else 1) = if a then -(1 * 1) else 1 * 1 by simp]
    cases a
    · exact (ratio_infty _ _).mul (ratio_infty _ _)
    · exact ((ratio_infty _ _).mul (ratio_infty _ _)).neg

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

omit [CharZero K] in
private lemma val_mult (v : Valuation K Γ) (a : Bool) (t : K)
    (h : ∀ q : ℚ, v (t - q) = 1) : v (mult a t) = 1 := by
  cases a <;>
    simp only [mult, Valuation.map_neg, map_mul, ratio, map_div₀, h, div_one, mul_one]

/-! ## Local fixed point choice

In the principal coordinate $u$ we interpolate by
$$Y=e+B(u - e)/L,\qquad L=1+r(1-B)(u - e)$$
with $B$ a value of the multiplier function. For nonzero multiplier there is also a fixed point
$e-r^{-1}$ if $r\ne0$. Compare the shifted $Y$ to the
determinant factor $B/L ^ 2$.
-/

private lemma val_fixed (v : Valuation K Γ) (hv : ∀ q : ℚ, v q ≤ 1)
    (e r : ℚ) (u B L : K) (hu : v u ≤ 1) (hB : B ≠ 0) (hL : L ≠ 0)
    (h : L = 1 + r * (1 - B) * (u - e)) :
    ∃ c : ℚ, v ((e + B * (u - e) / L) - c) ≤ v (B / L ^ 2) ∧
      (v B = 1 → v L ≠ 1 → v ((e + B * (u - e) / L) - c) < v (B / L ^ 2)) := by
  have sub (c : ℚ) : v (u - c) ≤ 1 := (v.map_sub _ _).trans (max_le hu (hv c))
  rcases le_or_gt (v L) 1 with h₁ | h₁
  · use e
    rw [add_sub_cancel_left, show B * (u - e) / L = B / L ^ 2 * ((u - e) * L) by field_simp,
      map_mul, map_mul]
    refine ⟨mul_le_of_le_one_right' (mul_le_one' (sub e) h₁), fun _ h₂ ↦ ?_⟩
    apply mul_lt_of_lt_one_right
    · exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (div_ne_zero hB (pow_ne_zero _ hL)))
    · exact (mul_le_of_le_one_left' (sub e)).trans_lt (h₁.lt_of_ne h₂)
  · have hr : (r : K) ≠ 0 := by
      intro eq
      rw [h, eq, zero_mul, zero_mul, add_zero, map_one] at h₁
      exact (lt_irrefl _ h₁)
    have le : v L ≤ max 1 (v B) := by
      rw [h]
      refine (v.map_add _ _).trans (max_le (by rw [map_one]; exact le_max_left _ _) ?_)
      rw [map_mul, map_mul]
      apply (mul_le_of_le_one_right' (sub e)).trans
      apply (mul_le_of_le_one_left' (hv r)).trans
      simpa using v.map_sub 1 B
    have le := (le_max_iff.mp le).resolve_left (not_le.mpr h₁)
    let c := e - r⁻¹
    refine ⟨c, ?_, fun eq ↦ ((h₁.trans_le le).ne' eq).elim⟩
    have id : (e + B * (u - e) / L) - c = (L * (u - c)) / L ^ 2 := by
      simp only [c, Rat.cast_sub, Rat.cast_inv]
      field_simp
      rw [h]
      ring
    rw [id, map_div₀, map_mul, map_div₀]
    apply div_le_div_of_nonneg_right _ zero_le
    exact (mul_le_of_le_one_right' (sub c)).trans le

/-! ## Interpolation formulas

`s` indicates the side variables (empty for inversion or reflection;
one variable in the pair change).
-/

variable [DecidableEq I]

variable [Fintype I]

omit [CharZero K] in
private lemma prod_fac (i : I) (s : Finset I) (B L : K) :
    ∏ k, fac i s B L k = det s B L := by
  simp only [fac, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [scale, det]

lemma paid_of_shifts (v : Valuation K Γ) (y : I → K)
    (hy : AlgebraicIndependent ℚ y) (f : I → K) (d : K) (hf : ∏ k, f k = d)
    (c : I → ℚ) (hle : ∀ k, v (y k - c k) ≤ v (f k))
    (hlt : ∃ k, v (y k - c k) < v (f k)) :
    ∃ j ∈ helpers 1 y, 1 < v (d * j) := by
  refine ⟨∏ k, (y k - c k)⁻¹, ⟨0, Generated.sep ⟨c, rfl⟩, by simp⟩, ?_⟩
  have pos (k : I) : 0 < v (y k - c k) :=
    pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (sub_ne_zero.mpr (ne_rat hy _ _)))
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, map_div₀, ← hf, map_prod, map_prod]
  apply (one_lt_div₀ (Finset.prod_pos (fun k _ ↦ pos k))).mpr
  obtain ⟨k, hk⟩ := hlt
  exact Finset.prod_lt_prod (fun j _ ↦ pos j) (fun j _ ↦ hle j) ⟨k, Finset.mem_univ k, hk⟩

private lemma pays (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s) (e r : ℚ)
    (a : Bool) (t B L : K) (hm : B = mult a t) (hl : L = den e r (x i) B)
    (hy : AlgebraicIndependent ℚ (extend (point x i s e B L) t))
    (hd : det s B L ≠ 0) :
    Pays x t (extend (point x i s e B L) t) (det s B L)
      (helpers 1 (extend (point x i s e B L) t)) := by
  have hB : B ≠ 0 := by rintro rfl; simp [det] at hd
  have hL : L ≠ 0 := by rintro rfl; simp [det] at hd
  intro O hq hx ht hnew
  let v := O.valuation
  have hv (q : ℚ) : v q ≤ 1 := (O.valuation_le_one_iff _).mpr (hq q)
  have hx' (k : I) : v (x k) ≤ 1 := (O.valuation_le_one_iff _).mpr (hx k)
  obtain ⟨c, hci, hcj⟩ := val_fixed v hv e r (x i) B L (hx' i) hB hL hl
  obtain ⟨q, hqt⟩ : ∃ q : ℚ, v B ≠ 1 → v (t - q) ≠ 1 := by
    by_cases hb : v B = 1
    · exact ⟨0, fun hn ↦ (hn hb).elim⟩
    rw [hm] at hb
    obtain ⟨q, hq⟩ := not_forall.mp (mt (val_mult v a t) hb)
    exact ⟨q, fun _ ↦ hq⟩
  let y := extend (point x i s e B L) t
  let f := extend (fac i s B L) 1
  let c' := extend (fun k ↦ if k = i then c else 0) q
  have t_le : v (t - q) ≤ 1 := (O.valuation_le_one_iff _).mpr (sub_mem ht (hq q))
  have hle (k : Option I) : v (y k - c' k) ≤ v (f k) := by
    cases k with
    | none =>
      change v (t - q) ≤ v 1
      rwa [map_one]
    | some k =>
      by_cases he : k = i
      · simpa [y, c', f, extend, point, fac, he, scale, hi] using hci
      · simp only [y, c', f, extend, Option.elim_some, point, fac, ite_eq_right he,
          Rat.cast_zero, sub_zero, one_mul, map_mul]
        exact mul_le_of_le_one_right' (hx' k)
  refine paid_of_shifts v y hy f _ ?_ c' hle ?_
  · rw [Fintype.prod_option]
    exact (one_mul _).trans (prod_fac i s B L)
  by_cases hb : v B = 1
  swap
  · refine ⟨none, ?_⟩
    change v (t - q) < v 1
    rw [map_one]
    exact t_le.lt_of_ne (hqt hb)
  by_cases hd : v L = 1
  swap
  · refine ⟨some i, ?_⟩
    simpa [y, c', f, extend, point, fac, scale, hi] using hcj hb hd
  exfalso
  rcases hnew with hn | ⟨k, hk⟩
  · apply hn
    change v (det s B L) = 1
    simp [det, map_div₀, hb, hd]
  · have hfk : v (f k) = 1 := by
      cases k with
      | none => exact map_one v
      | some k =>
        simp only [f, extend, Option.elim_some, fac, scale, map_mul]
        split_ifs <;> simp [map_div₀, hb, hd]
    apply hk
    change y k ∈ O
    rw [← sub_add_cancel (y k) (c' k)]
    exact add_mem ((O.valuation_le_one_iff _).mp ((hle k).trans_eq hfk)) (hq _)

lemma interpolation (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s) (e r : ℚ)
    (hne : den e r (x i) (-1) ≠ 0) :
    Interpolation x
      (point x i s e (-1) (den e r (x i) (-1))) (det s (-1) (den e r (x i) (-1))) 1 := by
  intro a
  let L := den e r (x i)
  let Y (b : K) := point x i s e b (L b)
  let D (b : K) := det s b (L b)
  let M : K → K := mult a
  have L1 : L 1 = 1 := by simp [L, den]
  have D1 : D 1 = 1 := by simp [D, det, L1]
  have Y1 : Y 1 = x := by
    funext k
    by_cases h : k = i <;> simp [Y, point, L1, h, scale]
  have sp {z : Option K} {b : K} (h : Specializes z M b) (hL : L b ≠ 0) :
      (∀ k, Specializes z (fun t ↦ Y (M t) k) (Y b k)) ∧
      Specializes z (fun t ↦ D (M t)) (D b) := by
    have co (u : K) : Specializes z (fun _ ↦ u) u := Specializes.const _
    have spL : Specializes z (fun t ↦ L (M t)) (L b) :=
      (co _).add (((co _).mul ((co _).sub h)).mul (co _))
    constructor
    · intro k
      by_cases he : k = i
      · simp only [Y, point, ite_eq_left he]
        exact (co _).add ((h.mul (co _)).div spL hL)
      simp only [Y, point, ite_eq_right he, scale]
      by_cases hs : k ∈ s
      · simp only [ite_eq_left hs]
        exact (spL.inv hL).mul (co _)
      · simp only [ite_eq_right hs]
        exact co _
    · exact (h.div (spL.pow _) (pow_ne_zero _ hL)).mul
        ((spL.inv hL).pow _)
  obtain ⟨h0, h1, hn⟩ := endpoints_mult (K := K) a
  have sp0 := sp h0 (by rw [L1]; exact one_ne_zero)
  rw [Y1, D1] at sp0
  have sp1 := sp h1 hne
  have spn := sp hn (by split; exact hne; simp [L1])
  refine ⟨fun t ↦ Y (M t), fun t ↦ D (M t),
    fun k ↦ ⟨sp0.1 k, sp1.1 k, ?_⟩, ⟨sp0.2, sp1.2, ?_⟩,
    Eventually.of_forall fun t _ ↦ pays x i s hi e r a t (M t) (L (M t)) rfl rfl⟩
  · cases a <;> simpa [Y1] using spn.1 k
  · cases a <;> simpa [D1] using spn.2

variable {x : I → K}

private lemma reflect (i : I) (e : ℚ) :
    Interpolation x (update x i (2 * e - x i)) (-1) 1 := by
  have hL : den e 0 (x i) (-1) = 1 := by simp [den]
  have h := interpolation x i ∅ (by simp) e 0 (by simp [hL])
  have hY : point x i ∅ e (-1) 1 = update x i (2 * e - x i) := by
    funext k
    by_cases he : k = i
    · simp [he, point]
      ring
    · simp [he, point, scale]
  simpa [hL, hY, det] using h

private lemma chart (i : I) (s : Finset I) (hi : i ∉ s) (hx : x i ≠ 0) :
    Interpolation x (point x i s 1 (-1) (x i)) (-1 / x i ^ (2 + s.card)) 1 := by
  have hL : den 1 (1 / 2) (x i) (-1) = x i := by
    simp only [den, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  have h := interpolation x i s hi 1 (1 / 2) (by rwa [hL])
  rw [hL, det, inv_pow, ← div_eq_mul_inv, div_div] at h
  simpa only [pow_add] using h

private lemma invert (i : I) (hx : x i ≠ 0) :
    Interpolation x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1 := by
  have hY : point x i ∅ 1 (-1) (x i) = update x i (x i)⁻¹ := by
    funext k
    by_cases he : k = i
    · simp [he, point]
      field_simp
      ring
    · simp [he, point, scale]
  simpa only [hY, Finset.card_empty, add_zero] using chart i ∅ (by simp) hx

private lemma pair (i j : I) (h : i ≠ j) (hx : x i ≠ 0) :
    Interpolation x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1 := by
  have hY : point x i {j} 1 (-1) (x i) = update (update x i (x i)⁻¹) j (x j / x i) := by
    funext k
    by_cases he : k = i
    · simp [he, point, h]
      field_simp
      ring
    by_cases he' : k = j
    · simp [he', h.symm, point, scale, div_eq_mul_inv, mul_comm]
    · simp [he, he', point, scale]
  simpa only [hY, Finset.card_singleton] using chart i {j} (by simpa) hx

end
end ElementaryInterpolation

theorem interpolation_one {I K : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]
    {x y : I → K} {d : K} (hx : AlgebraicIndependent ℚ x) (h : Move x y d 1) :
    Interpolation x y d 1 := by
  generalize he : (1 : ℕ) = n at h
  cases h with
  | reflect => exact ElementaryInterpolation.reflect _ _
  | invert => exact ElementaryInterpolation.invert _ (hx.ne_zero _)
  | pair i j h => exact ElementaryInterpolation.pair i j h (hx.ne_zero _)
  | monic => omega

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ExtendVolume
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending volume

A chart menu may be provided in an abstract rational field, embedded
in the working field. Extend a choice of volume (from a basis of the
abstract field's differentials) to differentials of the working field
and renormalize on the chosen affine coordinates. Thus we can apply
valuative domination to the working field directly.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Module KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

variable {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

private lemma extend_volume {L : Type} [Field L] [CharZero L] (φ : K →+* L)
    (x : I → K) (hai : AlgebraicIndependent ℚ (φ ∘ x)) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ (ℓ : Ω[L⁄ℚ] [⋀^I]→ₗ[L] L) (scale : K), scale ≠ 0 ∧
      ℓ (D ℚ L ∘ φ ∘ x) = 1 ∧
      ∀ f : I → K, ℓ (dlog ℚ ∘ φ ∘ f) = φ scale * φ (b.det (dlog ℚ ∘ f)) := by
  let e := Pi.basisFun L I
  obtain ⟨g, hg⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hai) e
  let ℓ := e.det.compLinearMap g
  have hn : ℓ (D ℚ L ∘ φ ∘ x) = 1 := by
    change e.det (g ∘ D ℚ L ∘ φ ∘ x) = 1
    rw [show g ∘ D ℚ L ∘ φ ∘ x = e from funext hg, e.det_self]
  let := φ.toAlgebra
  let δ := KaehlerDifferential.map ℚ ℚ K L
  let F i := (((e.coord i).comp g).restrictScalars K).comp δ
  let w := (Gauge.evalMatrix F b).det
  have hscale (u : I → Ω[K⁄ℚ]) : ℓ (δ ∘ u) = w * φ (b.det u) := by
    change e.det _ = _
    rw [Basis.det_apply]
    exact (Gauge.det_evalMatrix_mul b F u).symm
  let d := b.det (D ℚ K ∘ x)
  have hwd : w * φ d = 1 := by
    unfold d
    rw [← hscale,
      show δ ∘ D ℚ K ∘ x = D ℚ L ∘ φ ∘ x from funext fun _ => map_D .., hn]
  have hd : d ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at hwd; exact zero_ne_one hwd
  refine ⟨ℓ, d⁻¹, inv_ne_zero hd, hn, fun f => ?_⟩
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_left hwd, ← hscale,
    show δ ∘ dlog ℚ ∘ f = dlog ℚ ∘ φ ∘ f from funext fun _ => map_dlog ..]

lemma exists_menu {s : Stage} (φ : K →ₐ[ℚ] s.K)
    (x : I → K) (hx : AlgebraicIndependent ℚ x)
    (htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A]
    (f : A → I → K) (hf : ∀ a k, f a k ≠ 0)
    (J : A → K) (hJ : ∀ a, J a = b.det (fun k => dlog ℚ (f a k))) (hJ0 : ∀ a, J a ≠ 0) :
    ∃ m : Menu s I A, m.f = (fun a => φ ∘ f a) ∧ m.J = φ ∘ J := by
  classical
  have hai := hx.map' φ.injective
  obtain ⟨ℓ, scale, hc, hn, hℓ⟩ := extend_volume φ.toRingHom x hai b
  let t : (I ⊕ (A × I)) ⊕ (A ⊕ Unit) → K :=
    Sum.elim (Sum.elim x (Function.uncurry f)) (Sum.elim J (fun _ => scale))
  let tests := Finset.univ.image (φ ∘ t)
  have mem i : φ (t i) ∈ tests := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨{
    x := φ ∘ x
    independent := hai
    ℓ := ℓ
    norm := hn
    f := fun a => φ ∘ f a
    J := φ ∘ J
    scale := φ scale
    jac a := ?_
    tests := tests
    mem_x k := mem (.inl (.inl k))
    mem_f a k := mem (.inl (.inr (a, k)))
    mem_J a := mem (.inr (.inl a))
    mem_scale := mem (.inr (.inr ()))
    nonzero := ?_
    rational := ?_
  }, rfl, rfl⟩
  · rw [Function.comp_apply, hJ]
    exact hℓ _
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Function.comp_apply, map_ne_zero]
    rcases i with (k|⟨a,k⟩) | (a|_)
    · exact hx.ne_zero k
    · exact hf a k
    · exact hJ0 a
    · exact hc
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Set.range_comp, ← IntermediateField.adjoin_map, htop]
    exact ⟨_, trivial, rfl⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SpecializationOfExpressions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

variable {I K : Type} [Field K] {z : Option K}

namespace Specializes

lemma prod {y : K → I → K} {x : I → K} (s : Finset I)
    (hy : ∀ i, Specializes z (fun t => y t i) (x i)) :
    Specializes z (fun t => ∏ i ∈ s, y t i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hy i).mul ih

lemma eval_map {R : Type} [CommRing R] {f : K → R →+* K} {f₀ : R →+* K}
    {y : K → K} {x : K} (hy : Specializes z y x)
    (hf : ∀ r, Specializes z (fun t => f t r) (f₀ r)) (p : R[X]) :
    Specializes z (fun t => (p.map (f t)).eval (y t)) ((p.map f₀).eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [Polynomial.map_add, eval_add]
    exact ih.add jh
  | monomial n a =>
    simp only [map_monomial, eval_monomial]
    exact (hf a).mul (hy.pow n)

end Specializes

lemma Fiber.update [DecidableEq I] {y : K → I → K} {x : I → K}
    {f : K → K} {c : K} (h : Fiber z y x) (i : I) (hf : Specializes z f c) :
    Fiber z (fun t => update (y t) i (f t)) (update x i c) := by
  intro j
  by_cases e : j = i
  · simpa only [e, update_self]
  · simp only [update_of_ne e]
    exact h j

variable [CharZero K]

lemma lift_monic {x : I → K} (hx : AlgebraicIndependent ℚ x) (i : I)
    (p : K[X]) (hm : p.Monic) (hc : ∀ n, p.coeff n ∈ others x i) (y : K → I → K) :
    ∃ q : K → K[X], (∀ t, (q t).Monic ∧ (q t).natDegree = p.natDegree ∧
      ∀ n, (q t).coeff n ∈ others (y t) i) ∧
      ∀ z, Fiber z y x →
        Specializes z (fun t => (q t).eval (y t i)) (p.eval (x i)) ∧
        Specializes z (fun t => (derivative (q t)).eval (y t i)) ((derivative p).eval (x i)) := by
  -- Lift p to a monic polynomial with coefficients polynomials in the other variables.
  let J := {j // j ≠ i}
  let e (w : I → K) : MvPolynomial J ℚ →+* K :=
    (MvPolynomial.aeval (fun j : J => w j)).toRingHom
  have range (w : I → K) (a : K) : a ∈ others w i ↔ ∃ r, e w r = a := by
    rw [others, Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
    rfl
  have hinj : Injective (e x) := hx.comp _ Subtype.val_injective
  obtain ⟨r, rfl⟩ : ∃ r, Polynomial.map (e x) r = p :=
    (mem_map_range (e x)).mpr (fun n => (range x _).mp (hc n))
  have hr : r.Monic := hinj.monic_map_iff.mpr hm
  -- Thus specialize at the family.
  refine ⟨fun t => r.map (e (y t)), fun t => ⟨hr.map _, ?_, fun n => ?_⟩, fun z hz => ?_⟩
  · rw [hr.natDegree_map, hr.natDegree_map]
  · rw [coeff_map, range]
    exact ⟨_, rfl⟩
  · have he (a) : Specializes z (fun t => e (y t) a) (e x a) :=
      .mvaeval (fun j : J => hz j) a
    simp only [derivative_map]
    exact ⟨(hz i).eval_map he _, (hz i).eval_map he _⟩

variable [DecidableEq I] {x : I → K}

lemma Move.transport {x' : I → K} {d : K} {n : ℕ} (h : Move x x' d n)
    (hx : AlgebraicIndependent ℚ x) (y : K → I → K) :
    ∃ y' e, (∀ t, Move (y t) (y' t) (e t) n) ∧
      ∀ z, Fiber z y x → Fiber z y' x' ∧ Specializes z e d := by
  cases h with
  | reflect i a =>
    exact ⟨_, _, fun _ => .reflect i a, fun _ hz =>
      ⟨hz.update i ((Specializes.const _).sub (hz i)), .const _⟩⟩
  | invert i =>
    have hi := hx.ne_zero i
    exact ⟨_, _, fun _ => .invert i, fun _ hz =>
      ⟨hz.update i ((hz i).inv hi), .div (.const _) ((hz i).pow _) (pow_ne_zero _ hi)⟩⟩
  | pair i j hij =>
    have hi := hx.ne_zero i
    exact ⟨_, _, fun _ => .pair i j hij, fun _ hz =>
      ⟨(hz.update i ((hz i).inv hi)).update j ((hz j).div (hz i) hi),
        .div (.const _) ((hz i).pow _) (pow_ne_zero _ hi)⟩⟩
  | monic i p hm hd hc =>
    obtain ⟨q, hq, hspec⟩ := lift_monic hx i p hm hc y
    refine ⟨_, _, ?_, fun z hz =>
      ⟨hz.update i (hspec z hz).1, (hspec z hz).2⟩⟩
    intro t
    obtain ⟨hq, hdeg, hc⟩ := hq t
    rw [← hdeg] at hd ⊢
    exact .monic i _ hq hd hc

/-- Vary a generated expression along a family, with all specializations back
to the original tuple yielding the original expression. -/
theorem Generated.transport [Fintype I] {j : K} {l : Multiset ℕ} (h : Generated x j l)
    (hx : AlgebraicIndependent ℚ x) (y : K → I → K) :
    ∃ g, (∀ t, Generated (y t) (g t) l) ∧ ∀ z,
      (∀ i, Specializes z (fun t => y t i) (x i)) → Specializes z g j := by
  induction h generalizing y with
  | sep hsep =>
    obtain ⟨c, rfl⟩ := hsep
    refine ⟨_, fun t => .sep ⟨c, rfl⟩, fun z hz => ?_⟩
    exact .prod _ fun i => ((hz i).sub (.const _)).inv (sub_ne_zero.mpr (ne_rat hx i _))
  | step h _ ih =>
    obtain ⟨y', e, hm, hspec⟩ := h.transport hx y
    obtain ⟨g, hg, hspec'⟩ := ih (h.ai hx) y'
    exact ⟨_, fun t => .step (hm t) (hg t), fun z hz =>
      (hspec z hz).2.mul (hspec' z (hspec z hz).1)⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_GeneratedJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Unbounded.Switch.Stage.mk_ev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From separated to generated expressions

The stage stays fixed while the tuple gains coordinates. We induct on
the multiset of levels of all moves in the finite family of expressions.
Interpolation removes one move. Each move in an auxiliary expression
has strictly lower level.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open Multiset Filter

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {s : Stage} {x z : I → s.K} {d : s.K} {n : ℕ}

/-- Pay for a list plus any helpers by induction: we have freed up
one move of level `n` from the total complexity. -/
lemma pay {M : Multiset ℕ} (ih : ∀ M', IsDershowitzMannaLT M' M → At s M')
    (hx : AlgebraicIndependent ℚ x) (w : A → s.K) (c : A → Multiset ℕ)
    (hw : ∀ i, Generated x (w i) (c i)) (hM : M = n ::ₘ ∑ i, c i)
    (L : Finset s.K) (hL : ↑L ⊆ helpers n x) :
    ∃ T : Finset s.K, L ⊆ T ∧ (∀ i, w i ∈ T) ∧ Good x T := by
  classical
  choose l hl hlt using fun i : L => hL i.prop
  have lt : IsDershowitzMannaLT ((∑ i, c i) + ∑ i, l i) M := by
    refine ⟨_, _, {n}, by simp, rfl, by rw [add_comm, singleton_add, hM], ?_⟩
    intro m hm
    obtain ⟨i, -, hi⟩ := mem_sum.mp hm
    exact ⟨n, by simp, hlt i m hi⟩
  let w' := Sum.elim w (Subtype.val : L → s.K)
  let T := Finset.univ.image w'
  have mem (i) : w' i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨T, fun _ h => mem (.inr ⟨_, h⟩), fun i => mem (.inl i), ?_⟩
  refine ih _ lt hx w' (Sum.elim c l) ?_ (Fintype.sum_sum_type (Sum.elim c l)).symm T ?_
  · rintro (i | i)
    · exact hw i
    · exact hl i
  · simp [T]

/-- Produce the transported expression on `y t` corresponding to a request. -/
lemma fill (hx : AlgebraicIndependent ℚ x) (hz : AlgebraicIndependent ℚ z)
    {a σ : Bool} {y : s.K → I → s.K} {Δ : s.K → s.K}
    (hy : ∀ i, Endpoints a (fun t => y t i) (x i) (z i))
    (hΔ : Endpoints a Δ 1 d)
    {j : s.K} {l : Multiset ℕ} (request : Request x z d σ j l) :
    ∃ f : s.K → s.K, (∀ t, Generated (y t) (f t) l) ∧
      Specializes (some (state σ)) (fun t => Δ t * f t) j ∧
      (σ = a → Specializes none (fun t => Δ t * f t) j) := by
  obtain ⟨j', hj, rfl⟩ := request
  obtain ⟨f, hf, hspec⟩ := hj.transport (by cases σ; exact hx; exact hz) y
  refine ⟨f, hf, ?_, ?_⟩
  · cases σ
    · exact hΔ.1.mul (hspec _ (fun i => (hy i).1))
    · exact hΔ.2.1.mul (hspec _ (fun i => (hy i).2.1))
  · rintro rfl
    exact hΔ.2.2.mul (hspec _ (fun i => by cases σ <;> exact (hy i).2.2))

lemma switch_step (cs : CanSwitch s)
    {M : Multiset ℕ} (ih : ∀ M', IsDershowitzMannaLT M' M → At s M')
    (hx : AlgebraicIndependent ℚ x) (hz : AlgebraicIndependent ℚ z)
    (h : Interpolation x z d n)
    (σ : A → Bool) (w : A → s.K) (c : A → Multiset ℕ)
    (hr : ∀ i, Request x z d (σ i) (w i) (c i)) (hM : M = n ::ₘ ∑ i, c i)
    {J : Finset s.K} (cover : ∀ j ∈ J, ∃ i, w i = j)
    (hne : ∀ j ∈ J, j ≠ 0) :
    Good x J := by
  -- Use the analytic switch lemma on the set by choosing a request for each j.
  choose r re using fun j : J => cover j j.prop
  apply cs hne (fun j => σ (r j))
  intro a
  obtain ⟨y, Δ, hy, hΔ, hp⟩ := h a
  choose f gen spec inf using fun i => fill hx hz hy hΔ (hr i)
  refine ⟨fun j t => Δ t * f (r j) t, ⟨?_, ?_⟩, ?_⟩
  · intro j
    rw [← re j]
    exact spec _
  · intro j eq
    rw [← re j]
    exact inf _ eq
  · have hx' := eventually_algebraicIndependent hx (y := fun _ => x) (fun i => .const _)
    have hy' := eventually_algebraicIndependent hx (y := y) (fun i => (hy i).1)
    filter_upwards [hp, hx', hy', hΔ.1.eventually_ne one_ne_zero] with t hp hx' hy' hne
    refine ⟨y t, Δ t, _, hne, hp hx' hy' hne, fun L hL => ?_⟩
    -- Append the parameter to each expression, then use induction.
    let v (i) := f i t / (t - state (σ i))
    have hv (i) : Generated (extend (y t) t) (v i) (c i) := by
      unfold v
      have e : (state (σ i) : s.K) = (state (σ i) : ℚ) := by cases σ i <;> simp
      rw [e]
      exact (gen i t).append _ _
    obtain ⟨T, hT, mem, g⟩ := pay ih hy' v c hv hM L hL
    exact ⟨T, hT, fun j => ⟨_, mem (r j), (mul_div_assoc ..).symm⟩, g⟩

lemma remove {j : s.K} {c : Multiset ℕ} (h : Generated x j c) (hn : ¬ Separated x j) :
    ∃ z d n l, Move x z d n ∧ Request x z d true j l ∧ c = n ::ₘ l := by
  cases h with
  | sep h => exact (hn h).elim
  | step h tail => exact ⟨_, _, _, _, h, ⟨_, tail, rfl⟩, rfl⟩

lemma induction_aux (sep : SeparatedJacobianBound s) (cs : CanSwitch s)
    (inter : HasInterpolation s) (M : Multiset ℕ) : At s M := by
  classical
  induction M using (wellFounded_isDershowitzMannaLT (α := ℕ)).induction with
  | h M ih =>
    intro I _ _ x hx A _ w c hw hM J cover
    by_cases hall : ∀ i, Separated x (w i)
    · refine sep I x hx J (fun j hj => ?_)
      obtain ⟨i, rfl⟩ := cover _ hj
      exact hall i
    obtain ⟨k, hn⟩ := not_forall.mp hall
    -- Remove one move of the kth expression by switching.
    obtain ⟨z, d, n, l, move, req, eq⟩ := remove (hw k) hn
    refine switch_step cs ih hx (move.ai hx) (inter hx move)
      (fun i => decide (i = k)) w (Function.update c k l) ?_ ?_ cover ?_
    · intro i
      rcases eq_or_ne i k with rfl | h
      · simpa
      · rw [Function.update_of_ne h, decide_eq_false h]
        exact ⟨_, hw i, (one_mul _).symm⟩
    · have e := Finset.sum_update_of_mem (Finset.mem_univ k) c (c k)
      rw [Function.update_eq_self] at e
      rw [hM, e, Finset.sum_update_of_mem (Finset.mem_univ k), eq, cons_add]
    · intro j hj
      obtain ⟨i, rfl⟩ := cover j hj
      exact (hw i).ne_zero hx

theorem generatedJacobianBound (sep : SeparatedJacobianBound s) (cs : CanSwitch s)
    (inter : HasInterpolation s) : GeneratedJacobianBound s := by
  intro I _ _ x hx J h
  choose c hc using fun j : J => h j j.prop
  exact induction_aux sep cs inter _ hx Subtype.val c hc rfl J
    (fun j hj => ⟨⟨j, hj⟩, rfl⟩)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Switch parameter with prescribed local values

Variant of Main `lem:simultaneous-parameter`. We need a parameter in a
number field very close to one or the other switch state, with the state
prescribed independently at each place in a finite set. At one distinguished
infinite place we want it close to infinity instead. We control its height
and the *signed* sum of log distances to the states (including at the
distinguished place).

Here
* there is only one distinguished place (even if there are other infinite
  places requesting the same state);
* we use a second place (say one over 2) in place of the (2)-pulse;
* we allow real log precisions, adding analytic cost of one step per place
  in the set for rounding;
* we include the full `Gauge.fieldLoss`, sufficient for the costs in the
  degree-unbounded theorem. We can then apply the adelic covering estimate
  `Gauge.cover_many` from the dependency library.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Real Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type} [Field K] [NumberField K]

variable {S : Finset (Place K)} {w : Place K} {q : Place K → ℝ}

/-- Round a precision up, so the resulting radius (exp of minus the new
precision) is attained if the place is finite. -/
private lemma round_precision (v : Place K) (r : ℝ) :
    ∃ p, r ≤ p ∧ p ≤ r + ArithmeticJacobian.step v ∧ (¬ v.IsInf → ∃ a, v.abv a = exp (-p)) := by
  cases v with
  | inf => exact ⟨r, le_rfl, (add_zero _).ge, fun h => (h rfl).elim⟩
  | fin v =>
    let j := v.floorLog (-r)
    have hpos := zpow_pos v.step_pos j
    refine ⟨-log (v.step ^ j), ?_, ?_, fun _ => ?_⟩
    · linear_combination ((log_le_iff_le_exp hpos).mpr (v.step_floorLog_le (-r)))
    · have h : -r < log (v.step ^ j * v.step) :=
        (lt_log_iff_exp_lt (mul_pos hpos v.step_pos)).mpr (v.exp_lt_step_floorLog_mul (-r))
      rw [log_mul hpos.ne' v.step_pos.ne'] at h
      linear_combination h.le - ArithmeticJacobian.step_eq_log v
    · rw [neg_neg, exp_log hpos]
      exact v.exists_abv_eq_step_zpow j

private lemma exists_radii (hws : w ∈ S) (hw : w.IsInf) (hS : ∃ v ∈ S, v ≠ w)
    (hq : ∀ v, 0 ≤ q v) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R, Radii S w q A R := by
  classical
  obtain ⟨u, hu, huw⟩ := hS
  -- Reassign w's precision weight to the auxiliary place u.
  let q' (v : Place K) := q v + if v = u then w.weight * q w / u.weight else 0
  have hq' (v) : q v ≤ q' v :=
    le_add_of_nonneg_right <| ite_nonneg
      (div_nonneg (mul_nonneg w.weight_pos.le (hq w)) u.weight_pos.le) le_rfl
  have heq : (∑ v ∈ S.erase w, v.weight * q' v) = ∑ v ∈ S, v.weight * q v := by
    simp only [q', mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_erase.mpr ⟨huw, hu⟩),
      mul_div_cancel₀ _ u.weight_pos.ne']
    exact S.sum_erase_add (fun v => v.weight * q v) hws
  choose p hpl hpu hp using fun v => round_precision v (q' v)
  let P := ∑ v ∈ S.erase w, v.weight * p v
  let R (v) := if v = w then (A + P) / w.weight else if v ∈ S then -p v else 0
  have hwR : w.weight * R w = A + P := by
    rw [show R w = _ from ite_eq_left rfl, mul_div_cancel₀ _ w.weight_pos.ne']
  have hR v (hv : v ∈ S) (hne : v ≠ w) : R v = -p v := by simp [R, hv, hne]
  have supp : ∀ v ∉ S, R v = 0 := fun v hv => by
    simp [R, hv, show v ≠ w by rintro rfl; contradiction]
  refine ⟨R, supp, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hne
    rw [hR v hv hne]
    exact neg_le_neg ((hq' v).trans (hpl v))
  · rw [← mul_le_mul_iff_right₀ w.weight_pos, hwR]
    refine le_add_of_nonneg_of_le hA ((Finset.single_le_sum
      (f := fun v => v.weight * q v) (fun v _ => mul_nonneg v.weight_pos.le (hq v)) hws).trans ?_)
    rw [← heq]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpl v) v.weight_pos.le
  · rw [← Finset.add_sum_erase _ _ hws, hwR, add_assoc]
    have : (∑ v ∈ S.erase w, v.weight * R v) = -P := by
      rw [show -P = _ from (Finset.sum_neg_distrib _).symm]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
      rw [hR v hv hne, mul_neg]
    rw [this, add_neg_cancel, add_zero]
  · rw [hwR, ← heq, add_assoc, add_le_add_iff_left]
    have hP : P ≤ ∑ v ∈ S.erase w, v.weight * (q' v + ArithmeticJacobian.step v) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpu v) v.weight_pos.le
    apply hP.trans
    simp only [mul_add, Finset.sum_add_distrib, add_le_add_iff_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun v _ _ => mul_nonneg v.weight_pos.le (ArithmeticJacobian.step_nonneg v))
  · intro v hv
    by_cases hv' : v ∈ S
    · rw [hR v hv' (by rintro rfl; contradiction)]
      exact hp v hv
    · exact ⟨1, by rw [map_one, supp v hv', exp_zero]⟩

private lemma state_le (v : Place K) (a : Bool) : v.abv (state a) ≤ 1 := by cases a <;> simp

private lemma exists_far_disk (hw : w.IsInf) {r : ℝ} (hr : 1 ≤ r) :
    ∃ c : K, ∀ t : K, w.abv (t - c) ≤ r → 2 * r ≤ w.abv t ∧ w.abv t ≤ 5 * r := by
  let n := ⌈3 * r⌉₊
  have h : w.abv n = n := by
    cases w with
    | fin => simp at hw
    | inf w => exact w.map_natCast n
  have hl : 3 * r ≤ w.abv n := (Nat.le_ceil _).trans h.ge
  have hu : w.abv n < 3 * r + 1 := h.trans_lt (Nat.ceil_lt_add_one (by linarith))
  refine ⟨n, fun t ht => ?_⟩
  have h₁ := w.abv.sub_le 0 t n
  rw [zero_sub, zero_sub, AbsoluteValue.map_neg, AbsoluteValue.map_neg] at h₁
  have h₂ := w.abv.add_le (t - n) n
  rw [sub_add_cancel] at h₂
  constructor <;> linarith

private lemma finish_parameter {A : ℝ} {R : Place K → ℝ} {τ : Place K → Bool}
    (hw : w.IsInf) (hq : ∀ v, 0 ≤ q v)
    (hR : Radii S w q A R)
    (t : K) (hnear : ∀ v : Place K, v ≠ w → v.abv (t - state (τ v)) ≤ exp (R v))
    (hfar : 2 * exp (R w) ≤ w.abv t ∧ w.abv t ≤ 5 * exp (R w)) :
    Parameter S w τ q (A + 8) t ∧
      height t ≤ A + 8 + (∑ v ∈ S, v.weight * q v) + ∑ v ∈ S, v.weight * ArithmeticJacobian.step v := by
  have hRw := one_le_exp ((hq w).trans hR.large)
  have avoids (a : Bool) : t - state a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [he] at hfar
    linarith [state_le w a]
  have hsmall (v : Place K) (hv : v ≠ w) : v.abv (t - state (τ v)) ≤ 1 := by
    refine (hnear v hv).trans (exp_le_one_iff.mpr ?_)
    by_cases h : v ∈ S
    · exact (hR.small v h hv).trans (neg_nonpos.mpr (hq v))
    · exact (hR.support v h).le
  have hint (v : Place K) (hv : ¬ v.IsInf) : v.abv t ≤ 1 := by
    rw [← sub_add_cancel t (state (τ v))]
    exact (v.isNonarchimedean hv ..).trans <| max_le
      (hsmall v (by rintro rfl; contradiction)) (state_le v _)
  have h8 := add_one_le_exp 8
  have h8w : 6 * exp (R w) ≤ exp (R w + 8) := by
    rw [exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  refine ⟨⟨hint, avoids, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv hne
    exact (hnear v hne).trans (exp_le_exp.mpr (hR.small v hv hne))
  · rw [map_inv₀, exp_neg, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hR.large).trans (by linarith))
  · refine le_trans (b := ∑ v ∈ S, v.weight * (R v + arch v 8)) ?_ ?_
    · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos (avoids _))).mpr ?_) v.weight_pos.le
      rcases eq_or_ne v w with rfl | hne
      · have h := v.abv.sub_le t 0 (state (τ v))
        rw [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
        rw [arch_eq hw]
        linarith [state_le v (τ v)]
      · exact (hnear v hne).trans (exp_le_exp.mpr (le_add_of_nonneg_right
          (arch_nonneg _ (by norm_num))))
    simp only [mul_add, Finset.sum_add_distrib, hR.cost, add_le_add_iff_left]
    exact sum_le_hasMean (hasMean_arch _) (fun v => arch_nonneg v (by norm_num)) S
  · classical
    refine le_trans (b := w.weight * R w + 8) ?_ (by linear_combination hR.costPos)
    have h : HasMean (fun v => if v = w then R w else 0) (w.weight * R w) := by
      simpa using hasMean_of_support (S := {w}) (f := fun v => if v = w then R w else 0)
        (fun _ hv => ite_eq_right (mt Finset.mem_singleton.mpr hv))
    refine (hasMean_log_one t).le (h.add (hasMean_arch _)) fun v =>
      (log_le_iff_le_exp (lt_max_of_lt_right zero_lt_one)).mpr ?_
    rcases eq_or_ne v w with rfl | hne
    · rw [ite_eq_left rfl, arch_eq hw]
      exact max_le (by linarith) (by linarith)
    rw [ite_eq_right hne, zero_add]
    by_cases hv : v.IsInf
    · have hv' := v.abv.add_le (t - state (τ v)) (state (τ v))
      rw [sub_add_cancel] at hv'
      rw [arch_eq hv]
      exact max_le (by linarith [hsmall v hne, state_le v (τ v)]) (by linarith)
    · rw [arch_eq_zero hv, exp_zero]
      exact max_le (hint v hv) le_rfl

/-- Simultaneous parameter, with a budget `B` to allow avoiding exceptions. -/
theorem exists_parameters
    (hws : w ∈ S) (hw : w.IsInf) (hS : ∃ v ∈ S, v ≠ w)
    (τ : Place K → Bool) (hq : ∀ v, 0 ≤ q v)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ T : Finset K, exp B < T.card ∧ ∀ t ∈ T,
      Parameter S w τ q (B + fieldLoss K) t ∧
      height t ≤ B + fieldLoss K + (∑ v ∈ S, v.weight * q v) +
        ∑ v ∈ S, v.weight * ArithmeticJacobian.step v := by
  classical
  -- Log-radii with total cost A.
  let A := B + fieldLoss K - 8
  obtain ⟨R, hR⟩ := exists_radii hws hw hS hq (A := A)
    (by unfold A; linarith [fieldLoss_ge K])
  have h := hasMean_of_support hR.support
  rw [hR.cost] at h
  -- Centers.
  obtain ⟨far, hfar⟩ := exists_far_disk hw (one_le_exp ((hq w).trans hR.large))
  let c := fun v => if v = w then far else state (τ v)
  have hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1 := by
    have hne : ∀ᶠ v in cofinite, v ≠ w := (Set.finite_singleton w).compl_mem_cofinite
    filter_upwards [hne] with v hv
    simpa only [c, ite_eq_right hv] using state_le v (τ v)
  -- Adelic cover.
  obtain ⟨T, hcard, hT⟩ := cover_many h.light hR.attained c hc hB
    (by rw [h.eq]; unfold A; linarith)
  refine ⟨T, ?_, fun t ht => ?_⟩
  · exact lt_of_le_of_lt (exp_le_exp.mpr (le_mul_of_one_le_left hB
      (by exact_mod_cast Module.finrank_pos))) hcard
  rw [show B + fieldLoss K = A + 8 from (sub_add_cancel _ _).symm]
  exact finish_parameter hw hq hR t
    (fun v hv => by simpa only [c, ite_eq_right hv] using hT t ht v)
    (hfar t (by simpa [c] using hT t ht w))

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SpecializationPrecision
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Precision estimates for specializations

As in Main proof of `lem:switch`, the local precision needed for a
specialization of a rational function costs at most the total step cost
plus heights and a constant (all at scale `O(H)`). A single specialization
condition thus produces an affordable precision. We can then dominate any
finite number of these precisions by a common one.

All that is needed of the specializations is a local comparison on
representatives, for cocountably many parameters.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Real Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {s : Stage}

variable {S : ∀ i, Finset (Place (s.F i))} {q r : ∀ i, Place (s.F i) → ℝ}
variable {I : Type} {x : I → s.K}

private lemma Precision.add (hq : Precision S q) (hr : Precision S r) :
    Precision S (fun i v => q i v + r i v) := by
  obtain ⟨A, hA⟩ := hq.small
  obtain ⟨B, hB⟩ := hr.small
  refine ⟨fun i v => add_nonneg (hq.nonneg i v) (hr.nonneg i v), A + B, ?_⟩
  filter_upwards [hA, hB] with i ha hb
  simpa only [mul_add, add_mul, Finset.sum_add_distrib] using add_le_add ha hb

lemma precision_upper [Finite I] {p : I → ∀ i, Place (s.F i) → ℝ}
    (h : ∀ j, Precision S (p j)) :
    ∃ q, Precision S q ∧ ∀ j, p j ≤ q := by
  let P := Subtype (Precision S)
  have : Nonempty P := ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, 0, by simp⟩⟩
  have : IsDirectedOrder P := by
    constructor
    intro a b
    exact ⟨⟨_, a.2.add b.2⟩, fun i v => le_add_of_nonneg_right (b.2.nonneg i v),
      fun i v => le_add_of_nonneg_left (a.2.nonneg i v)⟩
  obtain ⟨q, hq⟩ := Finite.exists_le (fun j => (⟨_, h j⟩ : P))
  exact ⟨q.1, q.2, hq⟩

private lemma Admissible.precision_step (h : Admissible x S) :
    Precision S (fun _ v => ArithmeticJacobian.step v) :=
  ⟨fun _ _ => ArithmeticJacobian.step_nonneg _, h.small⟩

private lemma precision_arch {C : ℝ} (hC : 0 ≤ C) :
    Precision S (fun _ v => arch v C) := by
  refine ⟨fun _ v => arch_nonneg v hC, 1, ?_⟩
  filter_upwards [s.tends.eventually (eventually_ge_atTop C)] with i hi
  rw [one_mul]
  exact (sum_le_hasMean (hasMean_arch _) (fun v => arch_nonneg v hC) _).trans hi

lemma precision_log_one (z : s.K) :
    Precision S (fun i v => log (max (v.abv (s.ev z i)) 1)) := by
  obtain ⟨C, hC⟩ := s.ev_height z
  refine ⟨fun _ _ => log_nonneg (le_max_right _ _), C, ?_⟩
  filter_upwards [hC] with i hi
  exact (sum_le_hasMean (hasMean_log_one _) (fun _ => log_nonneg (le_max_right _ _)) _).trans hi

open Polynomial

/-- A bound on polynomial values in the unit box, at the level
of representatives. -/
private lemma precision_polynomial (S : ∀ i, Finset (Place (s.F i))) (p : Polynomial s.K) :
    ∃ q, Precision S q ∧
      ∀ u : s.K, ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.abv (s.ev u i) ≤ 1 →
        v.abv (s.ev (p.eval u) i) ≤ exp (q i v) := by
  obtain ⟨q, hq, bound⟩ := precision_upper (S := S) fun j : p.support =>
    precision_log_one (p.coeff j)
  refine ⟨_, (precision_arch (show 0 ≤ log p.support.card from log_natCast_nonneg _)).add hq, ?_⟩
  intro u
  rw [eval_eq_sum, sum_def]
  let t (j : ℕ) := p.coeff j * u ^ j
  have hm : ∀ᶠ i in s.u, ∀ j ∈ p.support,
      s.ev (t j) i = s.ev (p.coeff j) i * s.ev u i ^ j := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [s.ev_mul (p.coeff j) (u ^ j), s.ev_pow u j] with _ hm hp
    rwa [← hp]
  filter_upwards [hm, s.ev_sum p.support t] with i hm hs v hu
  rw [hs, exp_add]
  refine (isSeminorm_abv v).sum_bound (exp_pos _).le (fun j hj => ?_)
  rw [abv_place, hm j hj, map_mul, map_pow]
  apply (mul_le_of_le_one_right (v.abv.nonneg _)
    (pow_le_one₀ (v.abv.nonneg _) hu)).trans
  exact (le_max_left _ 1).trans ((le_exp_log _).trans
    (exp_le_exp.mpr (bound ⟨j, hj⟩ i v)))

private lemma add_one_estimate {F : Type} [Field F] [NumberField F]
    (v : Place F) (a : F) (ha : v.abv a ≤ exp (-(ArithmeticJacobian.step v + arch v (log 2)))) :
    1 ≤ exp (arch v (log 2)) * v.abv (a + 1) ∧
    v.abv (a + 1) ≤ exp (arch v (log 2)) := by
  by_cases hv : v.IsInf
  · rw [arch_eq hv]
    rw [arch_eq hv] at ha
    replace ha := ha.trans (exp_le_exp.mpr (neg_le_neg
      (le_add_of_nonneg_left (ArithmeticJacobian.step_nonneg _))))
    rw [exp_neg, exp_log (by norm_num)] at ha
    rw [exp_log (by norm_num)]
    have h₁ := v.abv.add_le (-a) (a + 1)
    have h₂ := v.abv.add_le a 1
    rw [neg_add_cancel_left, map_one, v.abv.map_neg] at h₁
    rw [map_one] at h₂
    constructor <;> linarith
  · rw [arch_eq_zero hv, add_zero] at ha
    have hpos : 0 < ArithmeticJacobian.step v := by
      cases v with
      | inf => exact (hv rfl).elim
      | fin v => exact ArithmeticJacobian.step_fin_pos v
    have hlt : v.abv a < v.abv 1 := by
      rw [map_one]
      exact ha.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hpos))
    rw [arch_eq_zero hv, exp_zero, one_mul, (v.isNonarchimedean hv).add_eq_max_of_ne hlt.ne,
      max_eq_right hlt.le, map_one]
    exact ⟨le_rfl, le_rfl⟩

private lemma precision_normalized (hS : Admissible x S)
    (p : Polynomial s.K) (hp : p.eval 0 = 1) :
    ∃ q, Precision S q ∧
      ∀ u : s.K, ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.abv (s.ev u i) ≤ exp (-q i v) →
        1 ≤ exp (arch v (log 2)) * v.abv (s.ev (p.eval u) i) ∧
        v.abv (s.ev (p.eval u) i) ≤ exp (arch v (log 2)) := by
  have hd : X ∣ p - 1 := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, eval_sub,
    eval_one, hp, sub_self])
  obtain ⟨f, hf⟩ := hd
  obtain ⟨r, hr, hbound⟩ := precision_polynomial S f
  have hq := (hS.precision_step.add (precision_arch (show 0 ≤ log 2 from
    log_nonneg (by norm_num)))).add hr
  refine ⟨_, hq, fun u => ?_⟩
  rw [sub_eq_iff_eq_add.mp hf, eval_add, eval_mul, eval_X, eval_one]
  filter_upwards [s.ev_add (u * f.eval u) 1, s.ev_one,
    s.ev_mul u (f.eval u), hbound u] with i ha h1 hm hb v hv
  rw [ha, h1, hm]
  apply add_one_estimate
  rw [map_mul]
  specialize hb v (hv.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (hq.nonneg i v))))
  have := mul_le_mul hv hb (v.abv.nonneg _) (exp_pos _).le
  rwa [← exp_add, neg_add', sub_add_cancel] at this

/-- Precision sufficient to compare a function with its specialization.
For a generic `t`, at places satisfying that precision, eventually the
local norm of the function is no smaller than that of the specialization,
up to a factor of 4 at infinity. -/
theorem precision_specializes (hS : Admissible x S)
    {g : s.K → s.K} {j : s.K} {z : Option s.K}
    (h : Specializes z g j) (hj : j ≠ 0) :
    ∃ q, Precision S q ∧
      ∀ᶠ t in cocountable, ∀ᶠ i in s.u, ∀ v : Place (s.F i),
        v.abv (s.ev (coord z t) i) ≤ exp (-q i v) →
        v.abv (s.ev j i) ≤ v.abv (s.ev (g t) i) * exp (arch v (log 4)) := by
  obtain ⟨f, d, hf, hd, hfd⟩ := h
  let n := C j⁻¹ * f
  obtain ⟨qn, hn, bn⟩ := precision_normalized hS n
    (by dsimp [n]; rw [eval_mul, eval_C, hf, inv_mul_cancel₀ hj])
  obtain ⟨qd, hd', bd⟩ := precision_normalized hS d hd
  refine ⟨_, hn.add hd', ?_⟩
  filter_upwards [hfd] with t ht
  let u := coord z t
  have he : j * n.eval u = g t * d.eval u := by
    dsimp [n, u]
    rw [eval_mul, eval_C, mul_inv_cancel_left₀ hj, ht]
  filter_upwards [s.ev_mul j (n.eval u), s.ev_mul (g t) (d.eval u),
    bn u, bd u] with i en ed bn bd v hv
  have h₁ := (bn v (hv.trans (exp_le_exp.mpr (neg_le_neg
    (le_add_of_nonneg_right (hd'.nonneg i v)))))).1
  have h₂ := (bd v (hv.trans (exp_le_exp.mpr (neg_le_neg
    (le_add_of_nonneg_left (hn.nonneg i v)))))).2
  rw [mul_comm] at h₁
  refine (le_mul_of_one_le_right (v.abv.nonneg _) h₁).trans ?_
  rw [← mul_assoc, ← map_mul, ← en, he, ed, map_mul, mul_assoc,
    show log 4 = log 2 + log 2 by rw [← log_mul]; all_goals norm_num,
    arch_add, exp_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (v.abv.nonneg _)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_NegligibleFieldCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absorbing field losses at any positive rate
-/

open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Exponential.RR.K Real Module

namespace OAI.NumberTheory.Vojta.Unbounded

theorem fieldLoss_le_cost (F : Type) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) :
    Gauge.fieldLoss F ≤ (164 + r⁻¹) * cost r F := by
  apply (SpanCost.fieldLoss_le F).trans
  rw [cost, normalizedLogDiscriminant, log_abs, ← SpanCost.log_rootDiscr_s845]
  have h := log_nonneg (SpanCost.root_one_le_s845 F)
  have d : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have p := one_le_rpow d hr.le
  have ri := inv_nonneg.mpr hr.le
  have dp := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) (finrank ℚ F)) hr
  rw [div_eq_mul_inv] at dp
  nlinarith [mul_nonneg ri (mul_nonneg (zero_le_one.trans p) h)]

theorem NegligibleFieldCost.fieldLoss {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hc : NegligibleFieldCost u H F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Gauge.fieldLoss (F i) ≤ ε * H i := by
  obtain ⟨r, hr, h⟩ := hc
  filter_upwards [h (fun r => (164 + r⁻¹) / ε)] with i hi
  refine (fieldLoss_le_cost (F i) (hr i)).trans ?_
  rw [← div_le_iff₀' hε, mul_div_right_comm]
  exact hi

end OAI.NumberTheory.Vojta.Unbounded
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_GenericParameter
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Availability of generic parameters

We can avoid countably many exceptions in the stage field. We are free
to take a growing cardinality budget (with cost within the tolerance),
which lets us avoid longer and longer initial lists.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Real Filter

variable {s : Stage} {I : Type} {x : I → s.K}
variable {S : ∀ i, Finset (Place (s.F i))} {q : ∀ i, Place (s.F i) → ℝ}

private lemma exists_generic (P : ∀ i, s.F i → Prop) (D : ℝ) {N : s.ι → ℕ}
    (hN : Tendsto N s.u atTop)
    (hmany : ∀ᶠ i in s.u, ∃ T : Finset (s.F i), N i < T.card ∧
      ∀ z ∈ T, P i z ∧ height z ≤ D * s.H i)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) :
    ∃ t, G t ∧ ∀ᶠ i in s.u, P i (s.ev t i) := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp (mem_cocountable.mp hG)
  let L i := (Finset.range (N i)).image (fun n => s.ev (f n) i)
  let Q i z := P i z ∧ height z ≤ D * s.H i ∧ z ∉ L i
  have hQ : ∀ᶠ i in s.u, Q i (Classical.epsilon (Q i)) := by
    filter_upwards [hmany] with i hi
    obtain ⟨T, hcard, hT⟩ := hi
    have hL : (L i).card ≤ N i := Finset.card_image_le.trans_eq (Finset.card_range _)
    obtain ⟨z, hz, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (hL.trans_lt hcard)
    exact Classical.epsilon_spec ⟨z, (hT z hz).1, (hT z hz).2, hne⟩
  obtain ⟨t, ht⟩ := s.exists_ev (fun i => Classical.epsilon (Q i))
    ⟨D, hQ.mono fun _ h => h.2.1⟩
  replace hQ : ∀ᶠ i in s.u, Q i (s.ev t i) :=
    (ht.and hQ).mono fun _ h => h.1.symm ▸ h.2
  refine ⟨t, ?_, hQ.mono fun _ h => h.1⟩
  by_contra htg
  obtain ⟨n, rfl⟩ := hf (show t ∈ {z | G z}ᶜ from htg)
  obtain ⟨i, hn, hi⟩ := ((hN.eventually (eventually_gt_atTop n)).and hQ).exists
  exact hi.2.2 (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)

/-- Choose one parameter in the stage field. -/
theorem generic_parameter (hc : NegligibleFieldCost s.u s.H s.F)
    (hS : Admissible x S)
    {w : ∀ i, Place (s.F i)} (hw : ∀ i, (w i).IsInf)
    (τ : ∀ i, Place (s.F i) → Bool) (hq : Precision S q) {ε : ℝ} (hε : 0 < ε)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) :
    ∃ t, G t ∧ ∀ᶠ i in s.u,
      Parameter (S i) (w i) (τ i) (q i) (ε * s.H i) (s.ev t i) := by
  let B i := ε / 2 * s.H i
  have hB : Tendsto B s.u atTop := s.tends.const_mul_atTop (half_pos hε)
  obtain ⟨C, hC⟩ := hq.small
  obtain ⟨D, hD⟩ := hS.small
  let base : Option Nat.Primes := some ⟨2, Nat.prime_two⟩
  refine exists_generic (fun i => Parameter (S i) (w i) (τ i) (q i) (ε * s.H i))
    (ε + C + D) (tendsto_nat_floor_atTop.comp hB) ?_ hG
  filter_upwards [hC, hD, hS.exhaust none, hS.exhaust base,
    hB.eventually (eventually_ge_atTop 0), hc.fieldLoss (half_pos hε)]
    with i hCi hDi hinf hbase hBi hloss
  obtain ⟨v, hv⟩ := Place.base_surjective (K := s.F i) base
  have hne : v ≠ w i := by
    intro heq
    have : base = none := hv.symm.trans ((congrArg Place.base heq).trans (hw i))
    simp [base] at this
  obtain ⟨T, hcard, hT⟩ := exists_parameters (hinf _ (hw i)) (hw i)
    ⟨v, hbase v hv, hne⟩ (τ i) (hq.nonneg i) hBi
  refine ⟨T, ?_, fun t ht => ?_⟩
  · exact Nat.cast_lt.mp <| (Nat.floor_le hBi).trans_lt <| (lt_add_one _).trans <|
      (add_one_le_exp _).trans_lt hcard
  obtain ⟨hp, hh⟩ := hT t ht
  have h : B i + Gauge.fieldLoss (s.F i) ≤ ε * s.H i := by
    unfold B
    linear_combination hloss
  refine ⟨{hp with cost := hp.cost.trans h}, ?_⟩
  rw [add_mul, add_mul]
  exact hh.trans (add_le_add (add_le_add h hCi) hDi)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_MonicReduction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction to monic polynomials

Given integral log differentials supported on certain variables,
we shear and generate them integrally using dlogs of polynomials
monic in the distinguished variable.

The integral reduction to the subfield in fewer variables uses
`OAI.NumberTheory.Vojta.Geometry.dlogIsometry` from the bounded-degree library. The shear
follows Main lines 3790–3797; we reuse
`LinearNormalization` (which notes ports under
Apache License 2.0; see its header). In particular our restriction
and scaling along a line are adapted from the proofs of
`base_shear` and `isIntegral_of_line_root` there.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields

variable {I K : Type} [Field K] [CharZero K]

section Restrict

open MvPolynomial

-- The dlog isometry lets us restrict the field while retaining
-- integrality. Write the resulting dlogs as differences of polynomial dlogs.
private lemma to_poly (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ω : Ω[K⁄ℚ]) (hint : ω ∈ logLattice ℚ O)
    (hhor : ω ∈ dSpan ℚ (Set.range x)) :
    ω ∈ Submodule.span O
      ((fun p : MvPolynomial I ℚ => dlog ℚ (aeval x p)) '' {p | p ≠ 0}) := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have h : ω ∈ Submodule.span O (dlog ℚ '' (E : Set K)) := by
    have e : Set.range (fun z => dlog ℚ (algebraMap E K z)) =
        dlog ℚ '' (E : Set K) := by
      change Set.range (dlog ℚ ∘ (Subtype.val : ↥(E : Set K) → K)) = _
      rw [Set.range_comp, Subtype.range_coe]
    rw [← e]
    refine dlogIsometry.restrict ℚ E O hQ ω hint ?_
    rwa [e, span_dlog_eq, dSpan_adjoin]
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz0 : z = 0
  · rw [hz0, dlog_zero]
    exact zero_mem _
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hz0
  rw [dlog_div _ hp hq]
  exact sub_mem
    (Submodule.subset_span ⟨p, ne_zero_of_map hp, rfl⟩)
    (Submodule.subset_span ⟨q, ne_zero_of_map hq, rfl⟩)

private lemma finite_span {R M α : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : Finset M} {f : α → M} {φ : α → Prop}
    (h : (T : Set M) ⊆ Submodule.span R (f '' {a | φ a})) :
    ∃ P : Finset α, (∀ p ∈ P, φ p) ∧ (T : Set M) ⊆ Submodule.span R (f '' (P : Set α)) := by
  obtain ⟨S, hS, hT⟩ := Submodule.subset_span_finite_of_subset_span h
  obtain ⟨P, hP, hfin, he⟩ := S.finite_toSet.exists_subset_finite_image_eq hS
  exact ⟨hfin.toFinset, fun _ hp => hP (hfin.mem_toFinset.mp hp),
    by rwa [hfin.coe_toFinset, he]⟩

end Restrict

section Direction

open MvPolynomial OAI.NumberTheory.Transcendence.Shared.LinearNormalization

-- Avoid the zero loci of all top components, normalizing to
-- keep the distinguished coordinate fixed in the shear.
private lemma direction (i : I) (P : Finset (MvPolynomial I ℚ))
    (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ v : I → ℚ, v i = 1 ∧
      ∀ p ∈ P, eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  have h : X i * (∏ p ∈ P, homogeneousComponent p.totalDegree p) ≠ 0 :=
    mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr
      (fun p hp => topComponent_ne_zero (hP p hp)))
  obtain ⟨w₀, hw⟩ := exists_base_nonzero ℚ h
  set w := algebraMap ℚ ℚ ∘ w₀
  rw [map_mul, eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hw
  refine ⟨(w i)⁻¹ • w, inv_mul_cancel₀ hw.1, fun p hp => ?_⟩
  rw [OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous _ _)]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw.1)) (hw.2 p hp)

end Direction

open OAI.NumberTheory.Transcendence.Shared.LinearNormalization Polynomial

private lemma eval_line (B : Subalgebra ℚ K)
    (p : MvPolynomial I ℚ) (w : I → B) (v : I → ℚ)
    (x : I → K) (t : K)
    (h : ∀ j, algebraMap B K (w j) + algebraMap ℚ K (v j) * t = x j) :
    aeval t (line p w v) = MvPolynomial.aeval x p := by
  let f : B[X] →ₐ[ℚ] K := (aeval t).restrictScalars ℚ
  change f (line p w v) = _
  have e : (fun j => f (C (w j) + C (algebraMap ℚ B (v j)) * X)) = x := by
    funext j
    simpa only [f, AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X,
      ← IsScalarTower.algebraMap_apply ℚ B K] using h j
  rw [line, MvPolynomial.comp_aeval_apply, e]

private lemma dlog_scale (a : ℚ) (ha : a ≠ 0) (z : K) :
    dlog ℚ z = dlog ℚ (algebraMap ℚ K a * z) := by
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  have e : dlog ℚ (algebraMap ℚ K a) = 0 := by
    rw [dlog, Derivation.map_algebraMap, smul_zero]
  rw [dlog_mul _ ((_root_.map_ne_zero _).mpr ha) hz, e, zero_add]

-- Restrict to the chosen line direction. The leading coefficient
-- is a nonzero rational number, so monic normalization does not
-- change dlog and retains coefficients in the subalgebra.
private lemma as_monic (B : Subalgebra ℚ K)
    (p : MvPolynomial I ℚ) (x : I → K) (v : I → ℚ) (t : K)
    (hw : ∀ j, x j - algebraMap ℚ K (v j) * t ∈ B)
    (htop : MvPolynomial.eval v
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0) :
    ∃ q : K[X], (q.Monic ∧ ∀ n, q.coeff n ∈ B) ∧
      dlog ℚ (MvPolynomial.aeval x p) = dlog ℚ (q.eval t) := by
  let w : I → B := fun j => ⟨_, hw j⟩
  set c := MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)
  let q := C (algebraMap ℚ B c⁻¹) * line p w v
  refine ⟨q.map (algebraMap B K), ⟨Monic.map _ ?_, fun n => ?_⟩, ?_⟩
  · have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_line_le p w v) (by
      rw [coeff_line_totalDegree]
      exact (_root_.map_ne_zero _).mpr htop)
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hd,
      coeff_line_totalDegree, ← map_mul, inv_mul_cancel₀ htop, map_one]
  · rw [coeff_map]
    exact (q.coeff n).property
  · rw [eval_map_algebraMap]
    unfold q
    rw [map_mul, aeval_C, eval_line B p w v x t (fun _ => sub_add_cancel _ _),
      ← IsScalarTower.algebraMap_apply]
    exact dlog_scale _ (inv_ne_zero htop) _

variable [DecidableEq I]

private lemma shifted_mem (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s)
    (c : I → ℚ) (hc : c i = 1) (j : I) (hj : j ∈ insert i s) :
    x j - algebraMap ℚ K (c j) * shear x i s c i ∈
      Algebra.adjoin ℚ (shear x i s c '' (s : Set I)) := by
  rw [show shear x i s c i = x i from ite_eq_right hi]
  rcases Finset.mem_insert.mp hj with h | h
  · rw [h, hc, map_one, one_mul, sub_self]
    exact zero_mem _
  · exact Algebra.subset_adjoin ⟨j, h, ite_eq_left h⟩

/--
Reduce a finite list of integral forms supported on the variables indexed
by `insert i s` to dlogs of monic polynomials in the distinguished variable,
after a shear. The coefficients are polynomial in the sheared `s`-variables.
-/
theorem reduce_monic
    (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (x '' (↑(insert i s) : Set I))) :
    ∃ c : I → ℚ, ∃ Q : Finset K[X],
      let z := shear x i s c
      (∀ q ∈ Q, q.Monic ∧ ∀ n, q.coeff n ∈ Algebra.adjoin ℚ (z '' (s : Set I))) ∧
      (T : Set Ω[K⁄ℚ]) ⊆ Submodule.span O
        ((fun q : K[X] => dlog ℚ (q.eval (z i))) '' (Q : Set K[X])) := by
  let A := insert i s
  let x₀ := x ∘ (Subtype.val : A → I)
  have e : Set.range x₀ = x '' (A : Set I) := by
    rw [Set.range_comp, Subtype.range_coe]
  obtain ⟨P, hP, hspan⟩ := finite_span (T := T)
    (fun ω hω => to_poly O hQ x₀ ω (hint hω) (by rw [e]; exact hhor hω))
  obtain ⟨v, hvi, htop⟩ := direction (⟨i, Finset.mem_insert_self ..⟩ : A) P hP
  let c (j : I) := if h : j ∈ A then v ⟨j, h⟩ else 0
  have ec (j : A) : c j = v j := dite_eq_left j.property
  have hc : c i = 1 := (ec ⟨i, Finset.mem_insert_self ..⟩).trans hvi
  let z := shear x i s c
  let B := Algebra.adjoin ℚ (z '' (s : Set I))
  have hw (j : A) : x₀ j - algebraMap ℚ K (v j) * z i ∈ B := by
    rw [← ec]
    exact shifted_mem x i s hi c hc j j.property
  refine ⟨c, ?_⟩
  dsimp only
  apply finite_span
  intro ω hω
  refine Submodule.span_mono ?_ (hspan hω)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, eq⟩ := as_monic B p x₀ v (z i) hw (htop p hp)
  exact ⟨q, hq, eq.symm⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_VerticalPivot
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pivoting vertically

Pick a monic polynomial to give the strongest vertical dlog among a
given finite family. Clear all vertical parts with this pivot. Since the
family is integral and we subtract integral multiples, the resulting
horizontal forms are still integral, ready for induction on the base
variables (using the dlog isometry).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields Polynomial KaehlerDifferential

variable {K : Type} [Field K] [CharZero K]

/-- Ordinary polynomial differentiation modulo horizontal forms. -/
lemma D_eval_sub (s : Set K) (p : K[X])
    (hp : ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) (t : K) :
    D ℚ K (p.eval t) - (derivative p).eval t • D ℚ K t ∈ dSpan ℚ s := by
  rw [← dSpan_adjoin, ← ker_dProj, LinearMap.mem_ker, map_sub, map_smul, dProj_D, dProj_D]
  let E := IntermediateField.adjoin ℚ s
  -- Lift the polynomial (as in LevelOne.Independent).
  obtain ⟨q, rfl⟩ : ∃ q : E[X], q.map (algebraMap E K) = p :=
    (mem_map_range _).mpr fun n =>
      ⟨⟨_, IntermediateField.algebra_adjoin_le_adjoin ℚ s (hp n)⟩, rfl⟩
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, Derivation.map_aeval, sub_self]

private lemma vert_spec (s : Set K) (p : K[X])
    (hp : ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) (t : K) :
    dlog ℚ (p.eval t) - vert t p • D ℚ K t ∈ dSpan ℚ s := by
  rw [dlog, vert, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (D_eval_sub s p hp t)

/--
Replace a finite family of monic polynomial tests by one pivot and a finite
family of integral horizontal forms. Any lattice containing the pivot dlog
and the new family contains the dlogs of the original tests.
-/
lemma pivot (O : ValuationSubring K) (s : Set K) (t : K) (ht : t ≠ 0)
    (Q : Finset K[X])
    (hQ : ∀ q ∈ Q, q.Monic ∧ ∀ n, q.coeff n ∈ Algebra.adjoin ℚ s) :
    ∃ p : K[X], p.Monic ∧ 1 ≤ p.natDegree ∧ (∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) ∧
      ∃ R : Finset Ω[K⁄ℚ],
        (R : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O ∧ (R : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ s ∧
        ∀ L : Submodule O Ω[K⁄ℚ], (R : Set Ω[K⁄ℚ]) ⊆ L → dlog ℚ (p.eval t) ∈ L →
          ∀ q ∈ Q, dlog ℚ (q.eval t) ∈ L := by
  classical
  -- Include X so the maximizing coefficient will be nonzero.
  obtain ⟨p, hp, hmax⟩ := (insert X Q).exists_max_image
    (fun q => O.valuation (vert t q)) (Finset.insert_nonempty ..)
  have hv : 0 < O.valuation (vert t p) :=
    lt_of_lt_of_le (O.valuation.pos_iff.mpr (by simp [vert, ht]))
      (hmax X (Finset.mem_insert_self ..))
  have hv' := O.valuation.pos_iff.mp hv
  have hd : derivative p ≠ 0 := fun h => hv' (by simp [vert, h])
  have hgood : p.Monic ∧ ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s := by
    rcases Finset.mem_insert.mp hp with e | h
    · rw [e]
      exact ⟨monic_X, fun n => by rw [coeff_X]; split <;> simp⟩
    · exact hQ p h
  -- Subtract the appropriate multiple of p from each q (on dlogs).
  let a (q : K[X]) := vert t q / vert t p
  let r (q : K[X]) := dlog ℚ (q.eval t) - a q • dlog ℚ (p.eval t)
  have ha (q) (hq : q ∈ Q) : a q ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hv]
    exact hmax q (Finset.mem_insert_of_mem hq)
  refine ⟨p, hgood.1, Nat.pos_of_ne_zero (derivative_ne_zero.mp hd), hgood.2,
    Q.image r, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hω
    exact sub_mem (dlog_mem ℚ O _)
      ((logLattice ℚ O).smul_mem ⟨_, ha q hq⟩ (dlog_mem ℚ O _))
  · intro ω hω
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hω
    have h := sub_mem (vert_spec s q (hQ q hq).2 t)
      ((dSpan ℚ s).smul_mem (a q) (vert_spec s p hgood.2 t))
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hv', sub_sub_sub_cancel_right] at h
    exact h
  · intro L hR hpL q hq
    exact (L.sub_mem_iff_left (L.smul_mem ⟨_, ha q hq⟩ hpL)).mp
      (hR (Finset.mem_image_of_mem r hq))

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_IntegralForms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing integral forms by generated charts

Over a field valued trivially on ℚ, a finite list of integral log forms
supported on the given independent variables can all be captured in the
dlog lattice of one chart with generated logarithmic Jacobian.

We induct on the set of variables needed. Make the tests monic in one
variable (by `MonicReduction`), replace that variable by a polynomial in it
(by `VerticalPivot`), then recurse horizontally. Both the shear used in the
reduction and the pivot substitution are generated by the results
in `CoordinateChanges`.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields
open Polynomial KaehlerDifferential Function

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
variable {x y z : I → K}

private lemma Routed.refl (x : I → K) : Routed x x :=
  ⟨0, 1, .refl _, fun _ => (one_mul _).symm⟩

private lemma Routed.ai (h : Routed x y) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ y := by
  obtain ⟨_, _, h', -⟩ := h
  exact h'.ai hx

private lemma Routed.trans (h : Routed x y) (h' : Routed y z) : Routed x z := by
  obtain ⟨n, d, hd, hvol⟩ := h
  obtain ⟨m, e, he, hvol'⟩ := h'
  refine ⟨max n m, d * e, (hd.mono (le_max_left ..)).trans (he.mono (le_max_right ..)), ?_⟩
  intro ℓ
  rw [hvol', hvol, ← mul_assoc, mul_comm e d]

private lemma route_monic (hx : AlgebraicIndependent ℚ x)
    (i : I) (p : K[X]) (hm : p.Monic) (hd : 1 ≤ p.natDegree)
    (hc : ∀ n, p.coeff n ∈ others x i) :
    Routed x (update x i (p.eval (x i))) := by
  refine ⟨_, _, link_monic hx i p hm hd hc, fun ℓ => ?_⟩
  -- Contract against all slots except i. Horizontals vanish by alternation,
  -- so we can use vertical differentiation.
  let f := ℓ.toMultilinearMap.toLinearMap (D ℚ K ∘ x) i
  have ker : dSpan ℚ (x '' {j | j ≠ i}) ≤ f.ker := by
    refine dSpan_le.mpr ?_
    rintro _ ⟨j, (hj : j ≠ i), rfl⟩
    exact ℓ.map_update_self (D ℚ K ∘ x) hj.symm
  have eq : f (D ℚ K (x i)) = ℓ (D ℚ K ∘ x) := by
    change ℓ (update (D ℚ K ∘ x) i ((D ℚ K ∘ x) i)) = _
    rw [update_eq_self]
  have hz := ker (D_eval_sub _ p hc (x i))
  rw [LinearMap.mem_ker, map_sub, map_smul, eq, sub_eq_zero] at hz
  rw [comp_update]
  exact hz

private lemma route_sub (hx : AlgebraicIndependent ℚ x) (i : I) (a : K)
    (ha : a ∈ others x i) :
    Routed x (update x i (x i - a)) := by
  have hc : ∀ n, (X - C a).coeff n ∈ others x i := by
    intro n
    rw [coeff_sub, coeff_X, coeff_C]
    exact sub_mem (by split <;> simp) (by split; exact ha; exact zero_mem _)
  simpa only [eval_sub, eval_X, eval_C] using
    route_monic hx i (X - C a) (monic_X_sub_C _) (natDegree_X_sub_C _).ge hc

private lemma route_shear (hx : AlgebraicIndependent ℚ x)
    (i : I) (s : Finset I) (hi : i ∉ s) (c : I → ℚ) :
    Routed x (shear x i s c) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shear x i ∅ c = x by funext j; simp [shear]]
    exact .refl x
  | @insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨hne, hi⟩ := hi
    let z := shear x i s c
    have e : shear x i (insert j s) c =
        update z j (z j - algebraMap ℚ K (c j) * z i) := by
      funext k
      by_cases h : k = j
      · simp [h, z, shear, hj, hi]
      · simp [z, shear, h]
    rw [e]
    exact (ih hi).trans (route_sub ((ih hi).ai hx) j _
      (mul_mem ((others z j).algebraMap_mem _) (mem_others z hne)))

-- Keep one ambient tuple throughout and induct on a subset of the indices,
-- fixing everything outside that subset. In particular the recursive call
-- leaves the distinguished pivot intact.
private theorem capture_aux (O : ValuationSubring K)
    (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (u : Finset I) (x : I → K) (hx : AlgebraicIndependent ℚ x)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (x '' (u : Set I))) :
    ∃ y, Routed x y ∧ (∀ j ∉ u, y j = x j) ∧
      (T : Set Ω[K⁄ℚ]) ⊆ Submodule.span O (Set.range (dlog ℚ ∘ y)) := by
  induction u using Finset.induction_on generalizing x T with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, dSpan_empty] at hhor
    refine ⟨x, .refl _, fun _ _ => rfl, fun ω hω => ?_⟩
    rw [show ω = 0 from (Submodule.mem_bot K).mp (hhor hω)]
    exact zero_mem _
  | @insert i s hi ih =>
    -- Shear so we can use monic polynomials.
    obtain ⟨c, Q, hcoeff, hspan⟩ := reduce_monic O hQ x i s hi T hint hhor
    let z := shear x i s c
    have rxz : Routed x z := route_shear hx i s hi c
    have hz := rxz.ai hx
    -- Pick the pivot polynomial and clear vertically.
    obtain ⟨p, hm, hd, hc, R, hR, hhor', useR⟩ :=
      pivot O (z '' (s : Set I)) (z i) (hz.ne_zero i) Q hcoeff
    let w := update z i (p.eval (z i))
    have hsi : (s : Set I) ⊆ {j | j ≠ i} := by
      rintro _ hj rfl
      exact hi hj
    have rzw : Routed z w := route_monic hz i p hm hd
      (fun n => Algebra.adjoin_mono (Set.image_mono hsi) (hc n))
    -- Recurse on s.
    have e : w '' (s : Set I) = z '' (s : Set I) :=
      Set.image_congr (fun _ hj => update_of_ne (hsi hj) _ _)
    obtain ⟨y, rwy, hfixed, hcap⟩ := ih w (rzw.ai hz) R hR (by rw [e]; exact hhor')
    refine ⟨y, rxz.trans (rzw.trans rwy), ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simpa only [w, update_of_ne hj.1, z, shear, ite_eq_right hj.2] using hfixed j hj.2
    · let L := Submodule.span O (Set.range (dlog ℚ ∘ y))
      have ei : y i = p.eval (z i) := (hfixed i hi).trans (update_self ..)
      have hp : dlog ℚ (p.eval (z i)) ∈ L := by
        rw [← ei]
        exact Submodule.subset_span ⟨i, rfl⟩
      have htests := useR L hcap hp
      intro ω hω
      refine Submodule.span_le.mpr ?_ (hspan hω)
      rintro _ ⟨q, hq, rfl⟩
      exact htests q hq

/-- Capture integral forms by one tuple with generated logarithmic Jacobian. -/
theorem exists_generated_chart [Fintype I] (O : ValuationSubring K)
    (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (hnorm : ℓ (D ℚ K ∘ x) = 1)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (Set.range x)) :
    ∃ y : I → K, ∃ l, Generated x (ℓ (dlog ℚ ∘ y)) l ∧ ℓ (dlog ℚ ∘ y) ≠ 0 ∧
      (T : Set Ω[K⁄ℚ]) ⊆ Submodule.span O (Set.range (dlog ℚ ∘ y)) := by
  have hx : AlgebraicIndependent ℚ x := by
    rw [ai_iff_li_differential]
    by_contra h
    exact one_ne_zero (hnorm.symm.trans (ℓ.map_linearDependent _ h))
  obtain ⟨y, ⟨n, d, hlink, hvol⟩, -, hcap⟩ :=
    capture_aux O hQ Finset.univ x hx T hint (by rwa [Finset.coe_univ, Set.image_univ])
  -- Terminate the chain by the separated expression with all shifts zero.
  have hsep : Separated y (∏ i, (y i)⁻¹) := ⟨fun _ => 0, by simp⟩
  obtain ⟨l, -, hg⟩ := hlink.gen (.sep hsep)
  have e : ℓ (dlog ℚ ∘ y) = d * ∏ i, (y i)⁻¹ := by
    change ℓ (fun i => (y i)⁻¹ • (D ℚ K ∘ y) i) = _
    rw [ℓ.map_smul_univ (fun i => (y i)⁻¹) (D ℚ K ∘ y),
      hvol, hnorm, mul_one, smul_eq_mul, mul_comm]
  rw [← e] at hg
  exact ⟨y, _, hg, hg.ne_zero hx, hcap⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_MonicInterpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial
open Function (update)

variable {I K : Type} [Field K]

/-- After some lower-level moves it suffices to profit in a single slot
with other slots integral. -/
private lemma Link.gain [Fintype I] [CharZero K] [DecidableEq I]
    {O : ValuationSubring K} {m n : ℕ} {y z : I → K} {d Δ : K}
    (h : Link m y z d) (hm : m < n) (hy : AlgebraicIndependent ℚ y)
    (i : I) (c : ℚ) (hint : ∀ j, j ≠ i → z j ∈ O)
    (hlt : O.valuation (z i - c) < O.valuation (Δ * d)) :
    ∃ j ∈ helpers n y, 1 < O.valuation (Δ * j) := by
  obtain ⟨j, ⟨l, hl, hl'⟩, hj⟩ := ElementaryInterpolation.paid_of_shifts O.valuation z (h.ai hy)
    (fun k => if k = i then Δ * d else 1) (Δ * d) (by simp)
    (fun k => if k = i then c else 0) (fun k => by
      split
      · subst k; exact hlt.le
      · simpa [O.valuation_le_one_iff] using hint k ‹_›)
    ⟨i, by simpa using hlt⟩
  obtain ⟨k, hk, hg⟩ := h.gen hl
  refine ⟨_, ⟨_, hg, fun e he => ?_⟩, by rwa [← mul_assoc]⟩
  rcases Multiset.mem_add.mp he with he | he
  · exact (hk e he).trans_lt hm
  · exact (hl' e he).trans_le (Nat.zero_lt_of_lt hm)

namespace MonicStep

private lemma mul_mix (a b s x y : K) (hb : b ≠ 0) :
    s * b * mix (a / b) x y = s * (b * x + a * (y - x)) := by
  rw [mix, mul_assoc, mul_add b, ← mul_assoc b, mul_div_cancel₀ _ hb]

-- Early normalization: clear the parameter denominator B in the
-- interpolation polynomial, giving f with leading coefficient a.
-- Integral normalization then produces q; differentiate its defining
-- identity composed with aX.
private lemma normal_form {R : Type} [CommRing R] [Algebra R K] {p : R[X]}
    (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (a b : R) (ha : a ≠ 0) (hb : algebraMap R K b ≠ 0) (x : K) :
    let A := algebraMap R K a
    let B := algebraMap R K b
    let s := A ^ (p.natDegree - 1) * B
    ∃ q : R[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      aeval (A * x) q = s * mix (A / B) x (aeval x p) ∧
      A * aeval (A * x) q.derivative = s * mix (A / B) 1 (aeval x p.derivative) := by
  let f := C b * X + C a * (p - X)
  have hc : f.coeff p.natDegree = a := by
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_sub, hm.coeff_natDegree,
      coeff_X, ite_eq_right (by omega), sub_zero, mul_one, mul_zero, zero_add]
  have hfd : f.natDegree = p.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hc.trans_ne ha)
    unfold f
    compute_degree!
    omega
  have hl : f.leadingCoeff = a := by rw [leadingCoeff, hfd, hc]
  have he : f.integralNormalization.comp (C a * X) = C (a ^ (p.natDegree - 1)) * f := by
    have h := integralNormalization_eval₂_leadingCoeff_mul
      (show 1 ≤ f.natDegree by omega) C X
    rwa [hl, hfd, eval₂_C_X, ← map_pow] at h
  have hne : f ≠ 0 := leadingCoeff_ne_zero.mp (hl.trans_ne ha)
  refine ⟨_, monic_integralNormalization hne, natDegree_integralNormalization.trans hfd, ?_⟩
  rw [mul_mix _ _ _ _ _ hb, mul_mix _ _ _ _ _ hb]
  simpa only [f, derivative_comp, derivative_C_mul, derivative_X, aeval_comp, aeval_C, aeval_X,
    map_mul, map_add, map_sub, map_one, map_pow (algebraMap R K), mul_one] using
    And.intro (congrArg (aeval x) he) (congrArg (aeval x) (congrArg derivative he))

variable [DecidableEq I] {x : I → K} {i j : I} {O : ValuationSubring K}

-- Either t is near the pole parameter, or B, A are units and Δ is small.
private lemma split (i : I) (k n : ℕ) {t p d : K} (ht : t ∈ O)
    (hx : ∀ h, x h ∈ O) (hp : p ∈ O) (hd : d ∈ O)
    (htwo : O.valuation (2 : K) = 1) :
    let A := t ^ k
    let B := (t - 2) ^ 2
    let r := A / B
    let Δ := mix r 1 d
    (O.valuation Δ ≠ 1 ∨ ∃ h, update x i (mix r (x i) p) h ∉ O) →
      O.valuation A = 1 ∧
        (O.valuation (t - 2) < 1 ∨ O.valuation (Δ * (A ^ n * B)) < 1) := by
  intro A B r Δ hnew
  have h : O.valuation (t - 2) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (sub_mem ht (ofNat_mem _ _))
  rcases h.lt_or_eq with h | h
  · have ht' := O.valuation.map_add_eq_of_lt_right (h.trans_eq htwo.symm)
    rw [sub_add_cancel, htwo] at ht'
    exact ⟨by rw [map_pow, ht', one_pow], .inl h⟩
  have hb : O.valuation B = 1 := by rw [map_pow, h, one_pow]
  have hr : O.valuation r = O.valuation A := by rw [map_div₀, hb, div_one]
  have ha : O.valuation A ≤ 1 := (O.valuation_le_one_iff _).mpr (pow_mem ht _)
  have hm {a b} (a' : a ∈ O) (b' : b ∈ O) : mix r a b ∈ O :=
    add_mem a' (mul_mem ((O.valuation_le_one_iff _).mp (hr.trans_le ha)) (sub_mem b' a'))
  have hy := (Function.forall_update_iff (a := i) x (fun _ z => z ∈ O)).mpr
    ⟨hm (hx i) hp, fun _ _ => hx _⟩
  have hne := hnew.resolve_right (not_exists_of_forall_not fun h => not_not.mpr (hy h))
  have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hm (one_mem _) hd)) hne
  have ha' : O.valuation A = 1 := by
    refine ha.eq_or_lt.resolve_right fun hs => hne ?_
    unfold Δ mix
    rw [O.valuation.map_add_eq_of_lt_left, map_one]
    rw [map_mul, hr, map_one]
    have hsub := (O.valuation_le_one_iff _).mpr (sub_mem hd (one_mem _))
    exact (mul_le_of_le_one_right' hsub).trans_lt hs
  refine ⟨ha', .inr ?_⟩
  rwa [map_mul, map_mul, map_pow, ha', hb, one_pow, mul_one, mul_one]

variable [CharZero K]

-- For scaling the interpolated output by s (a product of split linear factors).
private lemma link_scale (hx : AlgebraicIndependent ℚ x) (hij : i ≠ j) (n : ℕ) :
    let s := x j ^ n * (x j - 2) ^ 2
    Link 1 x (update x i (s * x i)) s := by
  simp only
  induction n with
  | zero =>
    have h := link_mul_sub hij 2 hx
    simpa only [Function.update_self, Function.update_of_ne hij.symm, Function.update_idem,
      Rat.cast_ofNat, pow_zero, one_mul, sq, mul_assoc, mul_comm (x i)] using
      h.trans (link_mul_sub hij 2 (h.ai hx))
  | succ n ih =>
    have h := ih.trans (link_mul (ih.ai hx) hij)
    simpa only [Function.update_self, Function.update_of_ne hij.symm, Function.update_idem,
      pow_succ', mul_comm _ (x j), mul_assoc] using h

variable [Fintype I]

-- When the normalized derivative is small, apply Critical.exists_monic_lower_degree to q.
-- After the level-one path (output scaling with factor s), our i-th
-- coordinate is q(u) and |Δ s| = |q'(u)|. Continue with the monic g
-- given by that lemma; the winning final shifts can all be zero since
-- |g(q(u))| < |Δ s g'(q(u))| and the other slots are integral.
private lemma critical {q : Polynomial (others x i)} {n : ℕ}
    (hm : q.Monic) (hd : 2 ≤ n) (hn : q.natDegree = n)
    {y : I → K} {Δ s u : K} (hy : AlgebraicIndependent ℚ y)
    (hv : ∀ k : ℕ, O.valuation ((k : K) + 1) = 1) (hx : ∀ h, x h ∈ O)
    (h : Link 1 y (update x i (aeval u q)) s)
    (he : O.valuation (Δ * s) = O.valuation (aeval u q.derivative))
    (hnz : Δ ≠ 0) (hs : O.valuation (Δ * s) < 1) :
    ∃ j ∈ helpers n y, 1 < O.valuation (Δ * j) := by
  subst n
  have hqnz : aeval u q.derivative ≠ 0 := by
    rw [← O.valuation.pos_iff, ← he, O.valuation.pos_iff]
    exact mul_ne_zero hnz (h.ne_zero hy)
  obtain ⟨g, hg, hgpos, hgdeg, hglt⟩ := Critical.exists_monic_lower_degree hv hm hd hqnz (he ▸ hs)
  have h' := link_monic (h.ai hy) i _ (hg.map (algebraMap (others x i) K))
    (by rwa [hg.natDegree_map]) (fun k => by
      rw [others_update, coeff_map]
      exact (g.coeff k).property)
  rw [hg.natDegree_map, derivative_map, Function.update_self, eval_map_algebraMap,
    eval_map_algebraMap, Function.update_idem] at h'
  apply ((h.mono hgpos).trans h').gain hgdeg hy i 0
    (fun k hk => by rw [Function.update_of_ne hk]; exact hx _)
  rwa [Function.update_self, Rat.cast_zero, sub_zero, ← mul_assoc, map_mul, he, mul_comm, ← map_mul]

omit [DecidableEq I] [Fintype I] in
private lemma integral_eval (hv : ∀ c, algebraMap ℚ K c ∈ O)
    (hx : ∀ h, x h ∈ O) (p : Polynomial (others x i)) {z : K} (hz : z ∈ O) :
    aeval z p ∈ O := by
  have h : others x i ≤ ⟨O.toSubsemiring, hv⟩ := Algebra.adjoin_le (by
    rintro _ ⟨k, -, rfl⟩
    exact hx k)
  let S : Subalgebra (others x i) K := ⟨O.toSubsemiring, fun c => h c.property⟩
  exact Algebra.adjoin_singleton_le (S := S) hz (aeval_mem_adjoin_singleton _ z)

-- The appended parameter here is x j. Produce a helper at an arbitrary
-- new valuation (the disjunction in Pays).
private lemma payment (hij : i ≠ j) (k : ℕ) {p : Polynomial (others x i)}
    (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hv : ∀ c, algebraMap ℚ K c ∈ O)
    (hx : ∀ h, x h ∈ O) :
    let A := x j ^ k
    let B := (x j - 2) ^ 2
    let r := A / B
    let y := update x i (mix r (x i) (aeval (x i) p))
    let Δ := mix r 1 (aeval (x i) p.derivative)
    AlgebraicIndependent ℚ y → Δ ≠ 0 →
      (O.valuation Δ ≠ 1 ∨ ∃ h, y h ∉ O) →
      ∃ z ∈ helpers p.natDegree y, 1 < O.valuation (Δ * z) := by
  intro A B r y Δ hy hnz hnew
  have hv' := OAI.NumberTheory.Vojta.Geometry.Dlog.val_nat O hv
  let s := A ^ (p.natDegree - 1) * B
  obtain ⟨ha, hor⟩ : O.valuation A = 1 ∧
      (O.valuation (x j - 2) < 1 ∨ O.valuation (Δ * s) < 1) :=
    split i k _ (hx _) hx (integral_eval hv hx p (hx _)) (integral_eval hv hx _ (hx _))
      (by simpa [one_add_one_eq_two] using hv' 1) hnew
  have hj : y j = x j := Function.update_of_ne hij.symm _ _
  have hA : A ≠ 0 := (_root_.map_ne_zero _).mp (ha.trans_ne one_ne_zero)
  have hB : B ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by simpa [hj] using ne_rat hy j 2))
  -- Normalize.
  have ht := mem_others x hij.symm
  let a : others x i := ⟨A, pow_mem ht _⟩
  let b : others x i := ⟨B, pow_mem (sub_mem ht (ofNat_mem _ _)) _⟩
  let u := A * x i
  obtain ⟨q, hq, hqd, he, he'⟩ := normal_form hm hd a b (Subtype.coe_ne_coe.mp hA) hB (x i)
  change aeval u q = s * mix r (x i) (aeval (x i) p) at he
  change A * aeval u q.derivative = s * Δ at he'
  have hlink : Link 1 y (update x i (aeval u q)) s := by
    have := link_scale hy hij (k * (p.natDegree - 1))
    simp only [hj, pow_mul] at this
    rw [he]
    simpa only [y, Function.update_self, Function.update_idem] using this
  by_cases hs : O.valuation (Δ * s) < 1
  · exact critical hq hd hqd hy hv' hx hlink
      (by rw [mul_comm, ← he', map_mul, ha, one_mul]) hnz hs
  · -- Otherwise t-2 lies in the maximal ideal. So we can just profit in
    -- the parameter slot since after scaling all coordinates are integral.
    have hu : u ∈ O := mul_mem (pow_mem (hx _) _) (hx _)
    have hint := (Function.forall_update_iff (a := i) x (fun _ z => z ∈ O)).mpr
      ⟨integral_eval hv hx q hu, fun _ _ => hx _⟩
    apply hlink.gain hd hy j 2 (fun k _ => hint k)
    rw [Rat.cast_ofNat, Function.update_of_ne hij.symm]
    exact (hor.resolve_right hs).trans_le (not_lt.mp hs)

private lemma endpoints (a : Bool) :
    ∃ k : ℕ, ∀ x y : K,
      Endpoints a (fun t => mix (t ^ k / (t - 2) ^ 2) x y) x y := by
  let k := if a then 2 else 1
  have hk : k ≠ 0 := by unfold k; split <;> decide
  let r (t : K) := t ^ k / (t - 2) ^ 2
  have here (t) (ht : (t - 2) ^ 2 ≠ 0) : Specializes (some t) r (r t) :=
    ((Specializes.id t).pow k).div (((Specializes.id t).sub (.const 2)).pow 2) ht
  have h₀ : Specializes (some 0) r 0 := by
    simpa [r, hk] using here 0 (by norm_num)
  have h₁ : Specializes (some 1) r 1 := by
    simpa [r, show (1 : K) - 2 = -1 by ring] using here 1 (by norm_num)
  have hn : Specializes none r (if a then 1 else 0) := by
    have h : Specializes none (fun t : K => t ^ 2 / (t - 2) ^ 2) 1 := by
      simpa [ElementaryInterpolation.ratio, div_pow] using
        (ElementaryInterpolation.ratio_infty (K := K) 0 2).pow 2
    cases a
    · simpa [r, k, div_mul_eq_mul_div, sq] using h.mul Specializes.recip
    · exact h
  refine ⟨k, fun x y => ?_⟩
  have hm {z b} (h : Specializes z r b) :
      Specializes z (fun t => mix (r t) x y) (mix b x y) :=
    (Specializes.const _).add (h.mul (.const _))
  refine ⟨?_, ?_, ?_⟩
  · simpa [mix] using hm h₀
  · simpa [mix] using hm h₁
  · cases a <;> simpa [mix] using hm hn

end MonicStep

open MonicStep

/-- Interpolation requirement for a monic move of degree at least two. -/
theorem interpolation_monic [CharZero K] [DecidableEq I] [Fintype I]
    {x : I → K} (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hc : ∀ n, p.coeff n ∈ others x i) :
    Interpolation x (update x i (p.eval (x i))) (p.derivative.eval (x i)) p.natDegree := by
  intro a
  obtain ⟨k, hk⟩ := endpoints (K := K) a
  let r (t : K) := t ^ k / (t - 2) ^ 2
  refine ⟨fun t => update x i (mix (r t) (x i) (p.eval (x i))), _, ?_, hk ..,
    Filter.Eventually.of_forall fun t _ => ?_⟩
  · intro j
    by_cases h : j = i
    · simp only [h, Function.update_self]
      exact hk ..
    · simpa [h, mix] using hk (x j) (x j)
  · -- Apply payment with p restricted to an appropriate coefficient ring.
    let S := others (extend x t) (some i)
    obtain ⟨q, he⟩ : ∃ q : Polynomial S, q.map (algebraMap S K) = p :=
      (mem_map_range (algebraMap S K)).mpr fun n =>
        ⟨⟨_, others_le_extend x i t (hc n)⟩, rfl⟩
    subst p
    have hq := monic_of_injective (f := algebraMap S K) Subtype.val_injective hm
    rw [hq.natDegree_map] at hd
    rw [extend_update, derivative_map, eval_map_algebraMap, eval_map_algebraMap, hq.natDegree_map]
    intro hy hnz O hv hx ht
    exact payment (j := none) (by simp) k hq hd hv (fun
      | some j => hx j
      | none => ht) hy hnz

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_NewPlaceBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Payment at new places

By valuative compactness, some finite list of helpers suffices at
all new places (eventually). We can actually add all places paid by
those helpers; the enlargement has small total step cost thanks to
moderate heights.

Compare `AdmissibleSupport` for related support construction
and `RadicalOutsideAdmissiblePlaces` for transfer outside a place family.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

variable {s : Stage} {I : Type} {x : I → s.K} {S : ∀ i, Finset (Place (s.F i))}

/-- Add the poles of a tuple. -/
private lemma enlarge (hS : Admissible x S) {L : Type} [Finite L] (a : L → s.K) :
    ∃ S', Admissible a S' ∧ (∀ i, S i ⊆ S' i) ∧
      ∀ i, ∀ v ∈ S' i, v ∉ S i → ∃ k, 1 < v.abv (s.ev (a k) i) := by
  classical
  have hf (i : s.ι) :
      {v : Place (s.F i) | ¬ ∀ k, v.abv (s.ev (a k) i) ≤ 1}.Finite :=
    eventually_cofinite.mp (eventually_all.mpr fun _ => Place.eventually_le_one _)
  let S' i := S i ∪ (hf i).toFinset
  have hsub (i) : S i ⊆ S' i := Finset.subset_union_left
  have hnew i (v : Place (s.F i)) (hv : v ∈ S' i) (hn : v ∉ S i) :
      ∃ k, 1 < v.abv (s.ev (a k) i) := by
    simpa [S', hn] using hv
  refine ⟨S', ⟨?_, ?_, ?_⟩, hsub, hnew⟩
  · exact fun p => (hS.exhaust p).mono fun i hi v hv => hsub i (hi v hv)
  · refine Eventually.of_forall fun i v hv => ?_
    simp [S'] at hv
    exact hv.2
  · obtain ⟨q, hq, hbound⟩ := precision_upper (S := fun i => S' i \ S i)
      fun k => precision_log_one (a k)
    obtain ⟨C, hC⟩ := hq.small
    obtain ⟨D, hD⟩ := hS.small
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i hc hd
    rw [add_mul, ← Finset.sum_sdiff (hsub i)]
    refine add_le_add (le_trans (Finset.sum_le_sum ?_) hc) hd
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨k, hk⟩ := hnew i v hv hn
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hbound k i v)) v.weight_pos.le
    simp only [max_eq_left hk.le]
    simpa using log_add_step_le one_ne_zero ((map_one v.abv).trans_lt hk)

variable [Finite I] {t d : s.K} {y : Option I → s.K} {Z : Set s.K}

/-- If all places outside the source set are tested, some finite helper
list succeeds simultaneously. -/
private lemma find_helpers (hS : Admissible x S)
    (ht : ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1)
    (hpay : Pays x t y d Z) :
    ∃ L : Finset Z, ∀ᶠ i in s.u, ∀ v ∉ S i,
      (v.abv (s.ev d i) = 1 ∧ ∀ k, v.abv (s.ev (y k) i) ≤ 1) ∨
      ∃ z ∈ L, 1 < v.abv (s.ev (d * (z : Z).val) i) := by
  classical
  let f (L : Finset Z) (w : s.Site) := w.2 ∉ S w.1 →
    (w.2.abv (s.ev d w.1) = 1 ∧ ∀ k, w.2.abv (s.ev (y k) w.1) ≤ 1) ∨
    ∃ z ∈ L, 1 < w.2.abv (s.ev (d * (z : Z).val) w.1)
  have mono : Monotone f := fun _ _ h _ ha hn =>
    (ha hn).imp_right fun ⟨z, hz, hp⟩ => ⟨z, h hz, hp⟩
  refine Spot.compact mono.directed_le fun p => ?_
  by_cases hp : ∀ᶠ w in p.l.toFilter, w.2 ∈ S w.1
  · exact ⟨∅, hp.mono fun _ hh hn => (hn hh).elim⟩
  rw [← Ultrafilter.eventually_not] at hp
  -- Escaping spot: exact transfer to the valuation ring. Compare
  -- `RadicalOutsideAdmissiblePlaces`, proof of `at_spot`.
  have he := p.escapes_of_outside hS hp
  have h1 : Ultrafield.mk 1 = s.inc 1 := by simp
  have mem (a : s.K) : a ∈ p.O ↔ ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) ≤ 1 := by
    rw [← p.O.valuation_le_one_iff]
    simpa only [map_one, Pi.one_apply] using p.test_exact he (s.mk_ev a) h1
  by_cases h : p.O.valuation d ≠ 1 ∨ ∃ k, y k ∉ p.O
  · have hx' k : x k ∈ p.O := by
      rw [mem]
      filter_upwards [hp, p.proj.eventually hS.poles] with w hw hx using hx _ hw k
    have ht' : t ∈ p.O := by
      rw [mem]
      filter_upwards [he none, p.proj.eventually ht] with w hw ht using ht _ hw
    obtain ⟨z, hz, hz'⟩ := hpay p.O p.rat hx' ht' h
    rw [← not_le, p.O.valuation_le_one_iff, mem, ← Ultrafilter.eventually_not] at hz'
    refine ⟨{⟨z, hz⟩}, hz'.mono fun _ hw _ => ?_⟩
    exact Or.inr ⟨_, Finset.mem_singleton_self _, not_le.mp hw⟩
  · push Not at h
    have hub := (mem _).mp ((p.O.valuation_le_one_iff _).mp h.1.le)
    have hlb : ∀ᶠ w in p.l.toFilter, 1 ≤ w.2.abv (s.ev d w.1) := by
      have := p.test_exact he h1 (s.mk_ev d)
      simp only [map_one, Pi.one_apply] at this
      exact this.mp h.1.ge
    refine ⟨∅, ?_⟩
    filter_upwards [hub, hlb, eventually_all.mpr fun k => (mem _).mp (h.2 k)]
      with w hu hl hy using fun _ => Or.inl ⟨le_antisymm hu hl, hy⟩

/-- Enlarge the source place family. This produces an admissible target
family including the places needed to account for the determinant.
Every added place is paid for by some helper on a finite list. -/
theorem exists_admissible_extension (hS : Admissible x S)
    (ht : ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1)
    (hpay : Pays x t y d Z) :
    ∃ S', Admissible y S' ∧ ∃ L : Finset s.K, ↑L ⊆ Z ∧ ∀ᶠ i in s.u,
      S i ⊆ S' i ∧ (∀ v ∉ S' i, v.abv (s.ev d i) = 1) ∧
      ∀ v ∈ S' i, v ∉ S i → ∃ z ∈ L, 1 < v.abv (s.ev (d * z) i) := by
  classical
  obtain ⟨L, h⟩ := find_helpers hS ht hpay
  obtain ⟨S', hS', hsub, hnew⟩ := enlarge hS (fun z : L => d * z.val.val)
  have ho : ∀ᶠ i in s.u, ∀ v ∉ S' i,
      v.abv (s.ev d i) = 1 ∧ ∀ k, v.abv (s.ev (y k) i) ≤ 1 := by
    filter_upwards [h, hS'.poles] with i h hp v hv
    refine (h v (fun hn => hv (hsub i hn))).resolve_right ?_
    rintro ⟨z, hz, hb⟩
    exact hb.not_ge (hp v hv ⟨z, hz⟩)
  refine ⟨S', ⟨hS'.exhaust, ho.mono fun i h v hv => (h v hv).2, hS'.small⟩,
    L.image Subtype.val, ?_, ?_⟩
  · intro z hz
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz
    exact z.property
  · filter_upwards [ho] with i h
    refine ⟨hsub i, fun v hv => (h v hv).1, fun v hv hn => ?_⟩
    obtain ⟨z, hz⟩ := hnew i v hv hn
    exact ⟨_, Finset.mem_image_of_mem _ z.property, hz⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_RadicalOutsideAdmissiblePlaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Outside an admissible family, change-of-variables pays joint radical

The valuation comparison transfers to comparisons of units
without errors, since we are outside the place family.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log)

variable {ι : Type} [Fintype ι] {s : Stage} {x z : ι → s.K} {J : Finset s.K} {e : s.K}
variable {S : ∀ t, Finset (Place (s.F t))}

omit [Fintype ι] in
lemma rad_le {K : Type} [Field K] [NumberField K] (y : ι → K) (v : Place K) :
    LinearForms.jointRad y v ≤ ArithmeticJacobian.step v := by
  unfold LinearForms.jointRad
  split
  · exact ArithmeticJacobian.step_nonneg _
  · exact le_rfl

private lemma at_spot (h : Linkage x J z e) (hS : Admissible x S)
    (p : Spot s) (hp : ∀ᶠ w in p.l.toFilter, w.2 ∉ S w.1) :
    ∀ᶠ w in p.l.toFilter,
      log (w.2.abv (s.ev e w.1)) + LinearForms.jointRad (fun i => s.ev (z i) w.1) w.2 ≤ 0 := by
  have hesc := p.escapes_of_outside hS hp
  have one : Ultrafield.mk 1 = s.inc 1 := by simp
  have lo (a : s.K) : p.O.valuation a ≤ 1 ↔
      ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) ≤ 1 := by
    simpa only [map_one, Pi.one_apply] using p.test_exact hesc (s.mk_ev a) one
  have hi (a : s.K) : 1 ≤ p.O.valuation a ↔
      ∀ᶠ w in p.l.toFilter, 1 ≤ w.2.abv (s.ev a w.1) := by
    simpa only [map_one, Pi.one_apply] using p.test_exact hesc one (s.mk_ev a)
  have val (a : s.K) (ha : p.O.valuation a = 1) :
      ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev a w.1) = 1 := by
    filter_upwards [(lo a).mp ha.le, (hi a).mp ha.ge] with w using le_antisymm
  have hx (i : ι) : p.O.valuation (x i) ≤ 1 := by
    rw [lo]
    filter_upwards [hp, p.proj.eventually hS.poles] with w hw hw' using hw' _ hw i
  rcases h.outside p.O p.rat hx with he | ⟨he, hz⟩
  · rw [← not_le, hi, ← Ultrafilter.eventually_not] at he
    filter_upwards [he, p.proj.eventually (s.ev_ne_zero h.nonzero)] with w hw hw'
    refine (add_le_add (le_refl _) (rad_le _ _)).trans ?_
    have hab : _ < w.2.abv 1 := (not_le.mp hw).trans_eq (map_one _).symm
    exact (log_add_step_le hw' hab).trans (by rw [map_one, Real.log_one])
  · have vals (i : ι) :
        ∀ᶠ w in p.l.toFilter, w.2.abv (s.ev (z i) w.1) = 1 ∧
          w.2.abv (1 - s.ev (z i) w.1) = 1 := by
      refine (val _ (hz i).1).and ?_
      filter_upwards [val _ (hz i).2, p.proj.eventually (s.ev_sub 1 (z i)),
        p.proj.eventually s.ev_one] with w hw hw1 hw2
      rwa [hw1, hw2] at hw
    filter_upwards [(lo e).mp he, eventually_all.mpr vals] with w hw hw'
    rw [LinearForms.jointRad, ite_eq_left hw', add_zero]
    exact Real.log_nonpos (w.2.abv.nonneg _) hw

lemma outside_bound (h : Linkage x J z e) (hS : Admissible x S) :
    ∀ᶠ t in s.u, ∀ v ∉ S t,
      log (v.abv (s.ev e t)) + LinearForms.jointRad (fun i => s.ev (z i) t) v ≤ 0 := by
  let f (_ : Unit) (w : s.Site) := w.2 ∉ S w.1 →
    log (w.2.abv (s.ev e w.1)) + LinearForms.jointRad (fun i => s.ev (z i) w.1) w.2 ≤ 0
  have hd : Directed (· ≤ ·) f := fun _ _ => ⟨(), le_rfl, le_rfl⟩
  have spots (p : Spot s) : ∃ b, ∀ᶠ w in p.l.toFilter, f b w := by
    use ()
    by_cases hp : ∀ᶠ w in p.l.toFilter, w.2 ∈ S w.1
    · exact hp.mono fun _ hw hn => (hn hw).elim
    · rw [← Ultrafilter.eventually_not] at hp
      exact (at_spot h hS p hp).mono fun _ hw _ => hw
  obtain ⟨_, h⟩ := Spot.compact hd spots
  exact h

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_RationalCharts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false

/-!
# Jacobian bounds on arbitrary rational charts

Valuative domination compares rational charts with generated ones
along a generic sequence. Its strictness clause restricts the penalty
to one step at a place where some chosen entry is a non-unit. We sum
over the active places and embed the rational function field in the
field of bounded-height elements.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch
namespace RationalCharts

variable {s : Stage} {I A : Type} (m : Menu s I A)

private lemma sum_score (i : s.ι) (S : Finset (Place (s.F i)))
    (out : ∀ v ∉ S, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1)
    (sel : Place (s.F i) → A) :
    ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) =
      ∑ v ∈ S, v.weight * (loc m.scale i v + m.score i v (sel v)) := by
  have scale : ∑ v ∈ S, v.weight * loc m.scale i v = 0 := by
    refine Eq.trans ?_ (Place.product_formula (s.ev m.scale i))
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro v hv
    by_contra h
    exact hv (by simp [loc, out v h _ m.mem_scale])
  simp_rw [mul_add, Finset.sum_add_distrib, scale, zero_add]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra h
  apply hv
  dsimp only
  rw [Menu.score, out v h _ (m.mem_J _), Real.log_one, ArithmeticJacobian.penalty_of_unit, sub_zero, mul_zero]
  exact fun k => out v h _ (m.mem_f _ k)

private lemma bound [Fintype I] [DecidableEq I] [Finite A]
    (hd : ValuativeDominationCriterion) (hg : s.GeneratedJacobianBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.u, ∀ sel : Place (s.F i) → A,
      ∑ᶠ v : Place (s.F i), v.weight * m.score i v (sel v) ≤ ε * s.H i := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨c, S, hc, hS, active, outside, slack⟩ := m.exists_admissible_support hδ
  obtain ⟨J, gen, compare⟩ := m.exists_comparison hc hd
  filter_upwards [outside, slack, compare, hg I m.x m.independent J gen S hS _ hδ]
    with i out hw hc' hj sel
  choose j mem h using hc'
  rw [sum_score m i (S i) out]
  refine le_trans (Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (h v (sel v) (active _ v hv)) v.weight_pos.le)) ?_
  simp_rw [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (hj j mem) (mul_le_mul_of_nonneg_left hw (by norm_num))).trans_eq (by ring)

private lemma factors (s : Stage) {K : Type} [Field K] [CharZero K]
    (φ : K →+* Ultrafield s.u s.F)
    (hφ : ∀ x : K, ∃ C, ∀ᶠ i in s.u, height ((φ x).rep i) ≤ C * s.H i) :
    ∃ ψ : K →ₐ[ℚ] s.K, ∀ x : K, (φ x).rep = s.ev (ψ x) := by
  choose f hf using fun x => s.inc_range.mpr (hφ x)
  let g : K →+* s.K := {
    toFun := f
    map_one' := s.inc.injective (by simp [hf])
    map_zero' := s.inc.injective (by simp [hf])
    map_mul' := fun _ _ => s.inc.injective (by simp [hf])
    map_add' := fun _ _ => s.inc.injective (by simp [hf])
  }
  exact ⟨g.toRatAlgHom, fun x => by rw [← hf x]; rfl⟩

end RationalCharts

theorem rationalJacobianBound_of_generated (hd : ValuativeDominationCriterion)
    (hg : ∀ s : Stage, NegligibleFieldCost s.u s.H s.F → s.GeneratedJacobianBound) :
    RationalJacobianBound := by
  intro ι K F _ _ _ _ _ u H hlim cheap φ hφ I _ _ x hx top b A _ _ f hf J hJ hJ0 ε hε
  let s : Stage := { F := F, u := u, H := H, tends := hlim, ι := ι }
  obtain ⟨ψ, hψ⟩ := RationalCharts.factors s φ hφ
  obtain ⟨m, hmf, hmJ⟩ := RationalCharts.exists_menu ψ x hx top b f hf J hJ hJ0
  have good := RationalCharts.bound m hd (hg s cheap) hε
  simp only [RationalCharts.Menu.score, hmJ, hmf, Function.comp_apply, ← hψ] at good
  exact good

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SeparatedChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local chart estimate after change of variables

Transfer the valuative comparison of `j * e` with products
of coordinates of `z` to all places, up to an adèlic error.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log exp)

variable {I : Type} [Fintype I] {s : Stage} {x z : I → s.K} {J : Finset s.K} {e : s.K}

private lemma logs {F : Type} [Field F] [NumberField F] {a b : F}
    {v : Place F} {T : Finset I} {C : ℝ} {y : I → F}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : v.abv (a * b) ≤ exp C * v.abv (∏ i ∈ T, y i)) :
    log (v.abv a) + log (v.abv b) ≤ C + ∑ i, log (max (v.abv (y i)) 1) := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (v.abv.pos ha),
    Real.exp_log (v.abv.pos hb), ← map_mul, Real.exp_sum]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [map_prod]
  simp_rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  exact (Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun _ _ => le_max_left _ 1)).trans
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun _ _ => zero_le_one.trans (le_max_right ..))
      (fun _ _ _ => le_max_right ..))

private lemma one_coeff (h : Linkage x J z e) {j : s.K} (hj : j ∈ J) :
    ∃ C : Error, ∀ᶠ t in s.u, ∀ v : Place (s.F t),
      log (v.abv (s.ev j t)) + log (v.abv (s.ev e t)) ≤
        C v.base + ∑ i, log (max (v.abv (s.ev (z i) t)) 1) := by
  let f (C : Error) (w : s.Site) : Prop :=
    log (w.2.abv (s.ev j w.1)) + log (w.2.abv (s.ev e w.1)) ≤
      C w.2.base + ∑ i, log (max (w.2.abv (s.ev (z i) w.1)) 1)
  have hm : Monotone f := fun _ _ h _ hw => le_trans hw (add_le_add_left (h _) _)
  apply Spot.compact hm.directed_le
  intro p
  obtain ⟨T, hT⟩ := h.chart p.O p.rat
  obtain ⟨C, hC⟩ := (p.test (s.mk_ev _) (s.mk_ev _)).mp (hT j hj)
  refine ⟨C, ?_⟩
  filter_upwards [hC, p.proj.eventually (s.ev_mul j e), p.proj.eventually (s.ev_prod T z),
    p.proj.eventually (s.ev_ne_zero (h.coeff j hj)), p.proj.eventually (s.ev_ne_zero h.nonzero)]
    with w hw hw1 hw2 ha hb
  rw [hw1, hw2] at hw
  exact logs ha hb hw

lemma chart_bound (h : Linkage x J z e) :
    ∃ C : Error, 0 ≤ C ∧ ∀ᶠ t in s.u, ∀ (v : Place (s.F t)), ∀ j ∈ J,
      log (v.abv (s.ev j t)) + log (v.abv (s.ev e t)) ≤
        C v.base + ∑ i, log (max (v.abv (s.ev (z i) t)) 1) := by
  choose c hc using fun j : J => one_coeff h j.property
  obtain ⟨C, hC⟩ := ((Set.finite_range c).insert 0).bddAbove
  refine ⟨C, hC (Set.mem_insert _ _), ?_⟩
  filter_upwards [eventually_all.mpr hc] with t ht v j hj
  have hle : c ⟨j, hj⟩ ≤ C := hC (.inr ⟨_, rfl⟩)
  exact (ht ⟨j, hj⟩ v).trans (add_le_add_left (hle _) _)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SeparatedJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated Jacobian bound

A Belyi polynomial changes variables in the translated charts.
`SeparatedChart` and `RadicalOutsideAdmissiblePlaces` give the local
inequalities. Summing cancels the correction by the product formula.
`AsymptoticJointRadical` then bounds the difference between the sum of
the heights and the joint radical.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Separated Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log)

private lemma collect {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    {S : Finset (Place K)} {C : Error} {z : ι → K} {e : K} {a : Place K → K}
    (hC : 0 ≤ C) (hz : Gauge.Light (LinearForms.jointRad z))
    (ha : ∀ v : Place K, log (v.abv (a v)) + log (v.abv e) ≤
      C v.base + ∑ i, log (max (v.abv (z i)) 1))
    (ho : ∀ v ∉ S, log (v.abv e) + LinearForms.jointRad z v ≤ 0) :
    (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) +
      Gauge.mean (LinearForms.jointRad z) ≤
      (∑ᶠ b, C b) + ∑ i, height (z i) := by
  classical
  let f (v : Place K) := if v ∈ S then log (v.abv (a v)) - ArithmeticJacobian.step v else 0
  have hf : Gauge.HasMean f (∑ v ∈ S, v.weight * (log (v.abv (a v)) - ArithmeticJacobian.step v)) := by
    have h (v) (hv : v ∉ S) : f v = 0 := ite_eq_right hv
    convert hasMean_of_support h using 1
    all_goals try with_reducible_and_instances rfl
    exact Finset.sum_congr rfl (fun v hv => by rw [show f v = _ from ite_eq_left hv])
  have he : Gauge.HasMean (fun v : Place K => log (v.abv e)) 0 :=
    Gauge.hasMean_log e
  have hl := (hf.add he).add hz.hasMean
  rw [add_zero] at hl
  refine hl.le ((hasMean_base K C).add
    (Gauge.hasMean_sum (fun i _ => hasMean_log_one (z i)))) (fun v => ?_)
  dsimp only [f]
  split_ifs with hv
  · linarith only [ha v, rad_le z v]
  · rw [zero_add]
    exact (ho v hv).trans (add_nonneg (hC _)
      (Finset.sum_nonneg fun i _ => Real.log_nonneg (le_max_right _ _)))

/-- Separated-chart estimate at any stage with cheap fields. -/
theorem separatedJacobianBound (hj : LinearForms.JointRadicalBound) (s : Stage)
    (hc : NegligibleFieldCost s.u s.H s.F) : s.SeparatedJacobianBound := by
  intro ι _ _ x hx J hsep S hS ε hε
  obtain ⟨z, e, h⟩ := exists_linkage hx hsep
  obtain ⟨C, hC, ha⟩ := chart_bound h
  filter_upwards [
    ha, outside_bound h hS, eventually_light h.independent,
    joint_bound hj hc h.independent (half_pos hε),
    s.tends.eventually (eventually_ge_atTop ((∑ᶠ b, C b) / (ε / 2)))]
    with t ha' ho hz ht he j hj'
  have hcollect := collect (a := fun v => s.ev (j v) t) hC hz (fun v => ha' v _ (hj' v)) ho
  rw [div_le_iff₀' (half_pos hε)] at he
  linarith only [hcollect, ht, he]

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_StateInterpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing an interpolation

We combine the state data and precision bounds to obtain one parameter,
with local comparisons from a chosen source selector to the pullbacks
`g j t / (t - state)`. Their log cost has small weighted sum.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Transcendence.Arith Real Filter

variable {s : Stage} {I : Type} {J : Finset s.K} {x : I → s.K}
variable {S : ∀ i, Finset (Place (s.F i))}
variable {σ : J → Bool} {a : Bool} {g : J → s.K → s.K}

private lemma ev_coord_state (t : s.K) :
    ∀ᶠ i in s.u, ∀ b : Bool,
      s.ev (coord (some (state b)) t) i = s.ev t i - state b := by
  filter_upwards [s.ev_one, s.ev_sub t 1] with i h1 h
  intro b
  cases b <;> simp [coord, h, h1]

private lemma choose_at_states (hc : NegligibleFieldCost s.u s.H s.F) (hS : Admissible x S)
    (hne : ∀ j ∈ J, j ≠ 0) (sel : ∀ i, Place (s.F i) → J)
    {w : ∀ i, Place (s.F i)} (hw : ∀ i, (w i).IsInf)
    (ha : ∀ᶠ i in s.u, σ (sel i (w i)) = a)
    (hg : AtStates σ a g)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, G t ∧ ∃ q : ∀ i, Place (s.F i) → ℝ, ∀ᶠ i in s.u,
      Parameter (S i) (w i) (σ ∘ sel i) (q i) (ε * s.H i) (s.ev t i) ∧
      ∀ v ∈ S i,
        v.abv (s.ev (sel i v) i) ≤
          v.abv (s.ev (g (sel i v) t) i) * exp (Gauge.arch v (log 4)) := by
  -- Index specializations at both states, and infinity for the repeated state.
  let L := J ⊕ {j : J // σ j = a}
  let f : L → J := Sum.elim id Subtype.val
  let z : L → Option s.K := Sum.elim (fun j => some (state (σ j))) (fun _ => none)
  have hspec : ∀ l, Specializes (z l) (g (f l)) (f l) := by
    rintro (j | j)
    · exact hg.1 j
    · exact hg.2 j.1 j.2
  choose p hp hcompare using fun l =>
    precision_specializes hS (hspec l) (hne _ (f l).2)
  obtain ⟨q, hq, hpq⟩ := precision_upper hp
  obtain ⟨t, ⟨ht, hcompare⟩, hparam⟩ :=
    generic_parameter hc hS hw (fun i => σ ∘ sel i) hq hε
      (hG.and (eventually_all.mpr hcompare))
  refine ⟨t, ht, q, ?_⟩
  filter_upwards [ha, hparam, s.ev_inv t, ev_coord_state t, eventually_all.mpr hcompare]
    with i he hparam hinv hstate hcompare
  refine ⟨hparam, fun v hv => ?_⟩
  -- At this place the selected index has a specialization that is close.
  have hl : ∃ l : L, f l = sel i v ∧
      v.abv (s.ev (coord (z l) t) i) ≤ exp (-q i v) := by
    rcases eq_or_ne v (w i) with rfl | h
    · refine ⟨Sum.inr ⟨_, he⟩, rfl, ?_⟩
      simpa only [← hinv] using! hparam.closeInfinity
    · refine ⟨Sum.inl (sel i v), rfl, ?_⟩
      simpa only [Function.comp_apply, ← hstate] using! hparam.close v hv h
  obtain ⟨l, e, h⟩ := hl
  rw [← e]
  exact hcompare l v (h.trans (exp_le_exp.mpr (neg_le_neg (hpq l i v))))

theorem exists_state_interpolation (hc : NegligibleFieldCost s.u s.H s.F)
    (hS : Admissible x S) (hne : ∀ j ∈ J, j ≠ 0)
    (sel : ∀ i, Place (s.F i) → J)
    (hswitch : ∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g t, SwitchTo x σ g t ∧ ∃ E : ∀ i, Place (s.F i) → ℝ, ∀ᶠ i in s.u,
      (∀ v : Place (s.F i), ¬ v.IsInf → v.abv (s.ev t i) ≤ 1) ∧
      (∑ v ∈ S i, v.weight * E i v) ≤ ε * s.H i ∧
      ∀ v ∈ S i,
        v.abv (s.ev (sel i v) i) ≤
          v.abv (s.ev (g (sel i v) t / (t - state (σ (sel i v)))) i) * exp (E i v) := by
  -- Pick a distinguished infinite place; its state stabilizes.
  let w : ∀ i, Place (s.F i) := fun _ => .inf Classical.ofNonempty
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff
    (P := fun a i => σ (sel i (w i)) = a) (f := s.u) |>.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨g, hg, hs⟩ := hswitch a
  obtain ⟨t, ht, q, hok⟩ :=
    choose_at_states (w := w) hc hS hne sel (fun _ => rfl) ha hg hs (half_pos hε)
  refine ⟨g, t, ht, fun i v => log (v.abv (s.ev t i - state (σ (sel i v)))) +
    Gauge.arch v (log 4), ?_⟩
  filter_upwards [hok,
    (s.tends.const_mul_atTop (half_pos hε)).eventually (eventually_ge_atTop (log 4)),
    ev_coord_state t, eventually_all.mpr fun j => s.ev_div (g j t) (t - state (σ j))]
    with i hok hscale hcoord hdiv
  obtain ⟨hp, hcompare⟩ := hok
  refine ⟨hp.integral, ?_, ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib]
    have ha := sum_le_hasMean (Gauge.hasMean_arch (log 4))
      (fun v => Gauge.arch_nonneg v (log_nonneg (by norm_num))) (S i)
    exact (add_le_add hp.cost (ha.trans hscale)).trans (by linarith)
  · intro v hv
    simp only [coord] at hcoord
    have hpos := v.abv.pos (hp.avoids (σ (sel i v)))
    rw [hdiv, hcoord, map_div₀, exp_add, exp_log hpos, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact hcompare v hv

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SwitchPrinciple
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Switch principle

This is the interpolation estimate of the manuscript's switch lemma. Given a
choice of Jacobian at each place, `exists_state_interpolation` supplies a common interpolation
parameter. The lemma `exists_admissible_extension` enlarges the set of places, preserves
admissibility for the target tuple and bounds the cost at each additional place.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter Real

/-- Accounting for a switch within a number field. -/
private lemma accounting {K : Type} [Field K] [NumberField K]
    {S S' : Finset (Place K)} {d : K} {E : Place K → ℝ} {j z : Place K → K}
    (hsub : S ⊆ S') (hd : ∀ v ∉ S', v.abv d = 1) (hj : ∀ v, j v ≠ 0)
    (hold : ∀ v ∈ S, v.abv (j v) ≤ v.abv (d * z v) * exp (E v))
    (hnew : ∀ v ∈ S', v ∉ S → 1 < v.abv (d * z v)) :
    ∑ v ∈ S, v.weight * (log (v.abv (j v)) - ArithmeticJacobian.step v) ≤
    (∑ v ∈ S', v.weight * (log (v.abv (z v)) - ArithmeticJacobian.step v)) +
    ∑ v ∈ S, v.weight * E v := by
  have hprod : ∑ v ∈ S', v.weight * log (v.abv d) = 0 := by
    have ho : ∀ v ∉ S', log (v.abv d) = 0 := fun v hv => by rw [hd v hv, log_one]
    exact (hasMean_of_support ho).eq.symm.trans (Gauge.hasMean_log d).eq
  have hmul (v : Place K) : v.abv (d * z v) ≤ exp (log (v.abv d) + log (v.abv (z v))) := by
    rw [map_mul, exp_add]
    exact mul_le_mul (le_exp_log _) (le_exp_log _) (v.abv.nonneg _) (exp_pos _).le
  let a (v : Place K) := log (v.abv d) + (log (v.abv (z v)) - ArithmeticJacobian.step v)
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ S, v.weight * a v := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ v.weight_pos.le
      have h := (hold v hv).trans (mul_le_mul_of_nonneg_right (hmul v) (exp_pos _).le)
      rw [← exp_add, ← log_le_iff_le_exp (v.abv.pos (hj v))] at h
      dsimp only [a]
      linarith only [h]
    _ ≤ ∑ v ∈ S', v.weight * a v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv hn =>
        mul_nonneg v.weight_pos.le ?_
      specialize hnew v hv hn
      have h := (log_add_step_le one_ne_zero ((map_one v.abv).trans_lt hnew)).trans
        ((log_le_iff_le_exp (one_pos.trans hnew)).mpr (hmul v))
      rw [map_one, log_one] at h
      dsimp only [a]
      linarith only [h]
    _ = _ := by simp only [a, mul_add, Finset.sum_add_distrib, hprod, zero_add]

private lemma bound_selection {s : Stage} {I : Type} [Finite I] {x : I → s.K}
    {S : ∀ i, Finset (Place (s.F i))} {J : Finset s.K} {σ : J → Bool}
    (hc : NegligibleFieldCost s.u s.H s.F) (hS : Admissible x S) (hne : ∀ j ∈ J, j ≠ 0)
    (hswitch : ∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t)
    {ε : ℝ} (hε : 0 < ε) (sel : ∀ i, Place (s.F i) → J) :
    ∀ᶠ i in s.u,
      ∑ v ∈ S i, v.weight * (log (v.abv (s.ev (sel i v) i)) - ArithmeticJacobian.step v) ≤ ε * s.H i := by
  obtain ⟨g, t, ⟨y, d, Z, _, hpay, hto⟩, E, he⟩ :=
    exists_state_interpolation hc hS hne sel hswitch (half_pos hε)
  obtain ⟨S', hS', L, hL, h⟩ := exists_admissible_extension hS (he.mono fun i hi => hi.1) hpay
  obtain ⟨T, hT, htarget, hgood⟩ := hto L hL
  filter_upwards [he, h, hgood S' hS' _ (half_pos hε),
    T.eventually_all.mpr fun z _ => s.ev_mul d z,
    J.eventually_all.mpr fun j hj => s.ev_ne_zero (hne j hj)] with i he h hg hm hn
  obtain ⟨_, hE, hold⟩ := he
  obtain ⟨hsub, hd, hnew⟩ := h
  have hloc (v : Place (s.F i)) : ∃ z ∈ T,
      (v ∈ S i →
        v.abv (s.ev (sel i v) i) ≤ v.abv (s.ev d i * s.ev z i) * exp (E i v)) ∧
      (v ∈ S' i → v ∉ S i → 1 < v.abv (s.ev d i * s.ev z i)) := by
    by_cases ha : v ∈ S' i ∧ v ∉ S i
    · obtain ⟨z, hz, hz'⟩ := hnew v ha.1 ha.2
      rw [hm z (hT hz)] at hz'
      exact ⟨z, hT hz, fun hv => (ha.2 hv).elim, fun _ _ => hz'⟩
    · obtain ⟨z, hz, hz'⟩ := htarget (sel i v)
      refine ⟨z, hz, ?_, fun hv hn => (ha ⟨hv, hn⟩).elim⟩
      rw [← hm z hz, hz']
      exact hold v
  choose z hz h₁ h₂ using hloc
  exact (accounting (z := fun v => s.ev (z v) i) hsub hd
    (fun v => hn _ (sel i v).2) h₁ h₂).trans
    ((add_le_add (hg z hz) hE).trans (le_of_eq (by ring)))

theorem canSwitch (s : Stage) (hc : NegligibleFieldCost s.u s.H s.F) : s.CanSwitch := by
  intro I _ x J hne σ hswitch S hS ε hε
  by_cases hJ : J.Nonempty
  · -- Use a maximizing selection.
    choose z hz hmax using fun i (v : Place (s.F i)) =>
      Finset.exists_max_image J (fun j => log (v.abv (s.ev j i))) hJ
    filter_upwards [bound_selection hc hS hne hswitch hε
      (fun i v => ⟨z i v, hz i v⟩)] with i hi j hj
    exact le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hmax i v _ (hj v)) _) v.weight_pos.le) hi
  · exact Eventually.of_forall fun _ _ hj =>
      (hJ ⟨_, hj (.inf Classical.ofNonempty)⟩).elim

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ValuativeDomination
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuative domination

Finishing `ValuativeDominationCriterion` from `DominationCriterion`. Lattice capture implies the corresponding
comparison on volumes. The dlog residue consequence from the bounded-degree
library gives strictness in the needed case (cf. the use of dlog isometry
and residues in `JacobianEnvelope`).
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields

namespace ValuativeDomination

open Module

section Basis

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-
The proof of `alt_basis` adapts `AlternatingMap.eq_smul_basis_det` from
Mathlib.LinearAlgebra.Determinant to module-valued alternating maps.
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen
-/
private lemma alt_basis (b : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) :
    f v = b.det v • f b := by
  let g := (LinearMap.toSpanSingleton R N (f b)).compAlternatingMap b.det
  have e : f = g := by
    refine b.ext_alternating (fun i h => ?_)
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.mp h)
    change f (b ∘ σ) = g (b ∘ σ)
    rw [f.map_perm, g.map_perm,
      show g b = f b from (show b.det b • f b = _ by rw [b.det_self, one_smul])]
  exact DFunLike.congr_fun e v

end Basis

variable {K I : Type} [Field K] [Fintype I]

/-- Compare volumes when one tuple lies in the lattice spanned by another;
equality of valuations forces equality of lattices (assuming nonzero volume). -/
private lemma volume (O : ValuationSubring K)
    {M : Type} [AddCommGroup M] [Module O M]
    (ℓ : M [⋀^I]→ₗ[O] K) (u v : I → M) (hu : ℓ u ≠ 0)
    (hv : ∀ i, v i ∈ Submodule.span O (Set.range u)) :
    O.valuation (ℓ v) ≤ O.valuation (ℓ u) ∧
      (O.valuation (ℓ v) = O.valuation (ℓ u) →
        Submodule.span O (Set.range u) = Submodule.span O (Set.range v)) := by
  classical
  have hli : LinearIndependent O u := by
    by_contra h
    exact hu (ℓ.map_linearDependent _ h)
  let L := Submodule.span O (Set.range u)
  let b : Basis I O L := Basis.span hli
  let w : I → L := fun i => ⟨_, hv i⟩
  have eu : L.subtype ∘ b = u := by
    funext i
    rw [Function.comp_apply, Basis.span_apply]
    rfl
  have ev : L.subtype ∘ w = v := rfl
  have e : ℓ v = (b.det w : K) * ℓ u := by
    rw [← ev, ← eu]
    exact alt_basis b (ℓ.compLinearMap L.subtype) w
  rw [e, map_mul]
  refine ⟨mul_le_of_le_one_left' (O.valuation_le_one _), fun h => ?_⟩
  have hd : IsUnit (b.det w) :=
    (O.valuation_eq_one_iff _).mpr (mul_right_cancel₀ (O.valuation.pos_iff.mpr hu).ne'
      (h.trans (one_mul _).symm))
  rw [← ev, Set.range_comp, ← Submodule.map_span, (b.is_basis_iff_det.mpr hd).2,
    Submodule.map_subtype_top]

end ValuativeDomination

/-- Valuative domination of logarithmic Jacobians by generated expressions. -/
theorem valuativeDomination : ValuativeDominationCriterion := by
  intro K I _ _ _ _ O hQ x ℓ hnorm S hS
  classical
  -- Capture all the test dlogs at once.
  have hint : (↑(S.image (dlog ℚ)) : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O := by
    intro ω hω
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hω
    exact dlog_mem ℚ O _
  have hhor : (↑(S.image (dlog ℚ)) : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (Set.range x) := by
    intro ω hω
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hω
    rw [← dSpan_adjoin]
    exact (dlog_mem_dSpan_iff ℚ).mpr (D_mem_dSpan (hS t ht))
  obtain ⟨y, l, hg, hn, hcap⟩ := ValuativeDomination.exists_generated_chart O hQ x ℓ hnorm _ hint hhor
  refine ⟨_, l, hg, fun f hf => ?_⟩
  let ℓ' : Ω[K⁄ℚ] [⋀^I]→ₗ[O] K :=
    ⟨ℓ.toMultilinearMap.restrictScalars O, ℓ.map_eq_zero_of_eq'⟩
  obtain ⟨hle, heq⟩ := ValuativeDomination.volume O ℓ' (dlog ℚ ∘ y) (dlog ℚ ∘ f) hn
    (fun i => hcap (Finset.mem_image_of_mem _ (hf i)))
  refine ⟨hle, ?_⟩
  -- Strictness: otherwise all test dlogs would lie in the lattice
  -- generated by dlogs of units, contradicting the residue test.
  rintro hu ⟨t, ht, ht0, htu⟩
  refine lt_of_le_of_ne hle (fun e => htu ((Dlog.val_eq_one_iff _ ht0).mpr
    (dlogIsometry.unit ℚ O hQ _ ?_)))
  have h := hcap (Finset.mem_image_of_mem _ ht)
  rw [heq e] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨i, rfl⟩
  have hne : f i ≠ 0 := O.valuation.pos_iff.mp (by rw [hu]; exact one_pos)
  exact ⟨f i, (Dlog.val_eq_one_iff _ hne).mp (hu i), rfl⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_RationalJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational Jacobian bound from the joint radical estimate

Interpolation for elementary and monic coordinate changes extends the
separated bound to generated charts. Valuative domination then gives the
estimate on arbitrary rational charts.
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open Switch

private theorem has_interpolation (s : Stage) : s.HasInterpolation := by
  intro ι _ _ x z d n hx hm
  by_cases h : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (h rfl).elim

/-- The joint radical estimate implies the Jacobian bound on rational targets. -/
theorem rationalJacobianBound_of_jointRadical_s845_oai (hj : LinearForms.JointRadicalBound) :
    RationalJacobianBound :=
  rationalJacobianBound_of_generated valuativeDomination fun s hc =>
    Stage.generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc) (has_interpolation s)

end OAI.NumberTheory.Vojta.Unbounded
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical_s845_oai
