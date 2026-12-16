-- Prove2me | Definitions.hex_e9.hex_ff.Def_OAIQ843VT036
-- name    : OAIQ843VT036
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T00:20:09.232502+00:00
-- url     : https://prove2.me/theorems/e9ff47ac-3bfd-51a5-9c82-1a4cf4bbf5ad
-- title:
--   Definitions bundle OAIQ843VT036 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 59 declarations of OpenAI's Lean: 3 definitions and 56 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.QC.Plane.cover`, `OAI.NumberTheory.Transcendence.QC.Plane.trace`, `OAI.NumberTheory.Vojta.Geometry.Numerical.numHom`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Geo_Cx_QisoLE`, `Transcendence_Geo_QC_Affine`, `Transcendence_Geo_QC_Cohom`, `Transcendence_Geo_QC_DirectImage`, `Transcendence_Geo_QC_PSpaceProof`, `Transcendence_Geo_QC_Plane`, `Transcendence_Geo_QC_Projective`, `Transcendence_Geo_Topos_AbLES`, `Transcendence_Geo_Topos_GodExact`, `Transcendence_Geo_Topos_Slice`, `Transcendence_PeriodRelations_Proper_SerreVanishing`, `Vojta_Geometry_Numerical_CurveDegree`, `Vojta_Geometry_Numerical_RestrictionInequalities`, `Vojta_Geometry_Numerical_ZeroDivisorDegree`.
--
--   **Imports.** It imports the bundle `OAIQ843VT035` of this split.
--
--   **Imported by** (directly, in this split): the proofs of `OAI_NumberTheory_Vojta_Comparison_slopeThreshold_eq`, `OAI.NumberTheory.Vojta.Comparison.slopeThreshold_eq_s843`, `OAI_NumberTheory_Vojta_Geometry_GoodTau_threshold_eq`, `OAI.NumberTheory.Vojta.Geometry.GoodTau.threshold_eq_s843`, `OAI_NumberTheory_Vojta_Geometry_Lang_specialize_step`, `OAI.NumberTheory.Vojta.Geometry.Lang.specialize_step_s843`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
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
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_56.hex_7e.Def_OAIQ843VT035

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_QisoLE
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearConstant _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearOfFunctor _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearTowerOfIsLinear _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-isomorphisms through a degree

`f.QisoLE b` means isomorphism on cohomology up to and including b.

Tower comparison lemmas with diagonal hypotheses (using completed
product totalization, no boundedness condition).
-/

section

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower.Hom

open CategoryTheory

variable {X : ℕ → Cx} {Y : ℕ → Cx}
variable {T : Tower X} {U : Tower Y}
variable (f : T.Hom U)

set_option maxRecDepth 4000000 in
lemma qisoLE_tot {b} (h : ∀ p, (f.app p).QisoLE b) : f.tot.QisoLE b :=
  fun i _ =>
    ⟨f.injective_tot_H i (fun p => (h p _ (by 
                                                exact (by rename_i ec_h0; exact (@_root_.id (@LE.le Int Int.instLEInt (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) p) b) (@Decidable.byContradiction (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) b) (Int.decLe (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) b) fun (a : Not (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) b)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))))))) Bool.true)
    (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.combine_sat' (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le b i ec_h0) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int
    (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt
    (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt b (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@Lean.Omega.Int.lt_of_not_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) b a))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (Int.natCast_nonneg p) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
    (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))).2) (fun p => (h p _ (by 
                                                                                 exact (by rename_i ec_h0; exact (@_root_.id (@LE.le Int Int.instLEInt (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) b) (@Decidable.byContradiction (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b) (Int.decLe (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b) fun (a : Not (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.combine_sat' (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le b i ec_h0) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt b (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@Lean.Omega.Int.lt_of_not_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b a))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (Int.natCast_nonneg p) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))).1),
     f.surjective_tot_H i (fun p => (h p _ (by 
                                                 exact (by rename_i ec_h0; exact (@_root_.id (@LE.le Int Int.instLEInt (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) b) (@Decidable.byContradiction (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b) (Int.decLe (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b) fun (a : Not (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.combine_sat' (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le b i ec_h0) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt b (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@Lean.Omega.Int.lt_of_not_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) b a))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (Int.natCast_nonneg p) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))).2) (fun _ => (h _ _ (by 
                                                                                  exact (by rename_i ec_h0 ec_h1; exact (@_root_.id (@LE.le Int Int.instLEInt (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) b) (@Decidable.byContradiction (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) b) (Int.decLe (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) b) fun (a : Not (@LE.le Int Int.instLEInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) b)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible
    (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Lean.Omega.Constraint.combine_sat' (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (Lean.Omega.Constraint.mk (@Option.none Int) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) b i) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le b i ec_h0) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) b i) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr b (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i
    (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt b (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Lean.Omega.Int.lt_of_not_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) b a))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1)
    (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))
    (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1)
    (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_1 b i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt ec_h1) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Int.natCast_add ec_h1 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
    (@Nat.cast Int instNatCastInt ec_h1) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt ec_h1) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt ec_h1) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) b (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr b (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) b (@Lean.Omega.LinearCombo.coordinate_eval_0 b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int
    (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))))))))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@Nat.cast Int instNatCastInt ec_h1) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) Int.instLEInt (Int.natCast_nonneg ec_h1) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int b (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt ec_h1) (@Lean.Omega.LinearCombo.coordinate_eval_2 b i (@Nat.cast Int instNatCastInt ec_h1) (@List.nil Int))))))))))).1)⟩

end Tower.Hom
end OAI.NumberTheory.Transcendence.Cx
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exactness of Godement cohomology

* Preservation of short exact sequences (even degreewise exactness),
  termwise lower bounds, quasi-isomorphisms, low vanishing and low
  quasi-isomorphisms, **without boundedness assumptions**.
* For sections on a sheaf U we can weaken stalk hypotheses to points
  meeting U (e.g. `qiso_onCochains`).

Method: each Godement step is a product on sections, hence preserves
various kinds of exactness; iterate by the stalk property as filtered
colimit of sections. Product totalization is also exact in the needed senses.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace CxSh
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

open Cx.Tower (vdeg)
open scoped Cx.Tower

namespace Hom
variable (f : A.Hom B) (g : B.Hom C)

lemma qisoLE_onCochains (U : Sh S) {b}
    (h : ∀ p, U p → (f.app p).QisoLE b) :
    (f.onCochains U).QisoLE b := by
  intro i hi
  apply (f.test_H_onCochains_iff (.id _) U .bij i).mpr
  exact (f.cosimp.sec U).tower.qisoLE_tot
    (fun n j hj => f.test_H_step_onSection (.id B) U .bij j (fun p x => h p x j hj) n) i hi

lemma qiso_onCochains (U : Sh S) (h : ∀ p, U p → (f.app p).Qiso) :
    (f.onCochains U).Qiso :=
  fun i => f.qisoLE_onCochains U (fun p x => (h p x).qisoLE i) i le_rfl

variable {f g}

namespace Qiso

lemma onCochains (h : f.Qiso) (U : Sh S) : (f.onCochains U).Qiso :=
  f.qiso_onCochains U fun p _ => h p

end Qiso
end Hom

end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbLES
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology long exact sequence for abelian sheaves

`AbSh.ShortExact.connOn`, `conn`, `lesOn`, `les`.
Boundary takes the differential of a lift, with positive sign.
It is unchanged under the `AbShift` identification for other
single-degree placements.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K] {i j : ℤ}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {f : A.Hom B} {g : B.Hom C}

/-! ## Isomorphisms -/

lemma Hom.bijective_HOn (f : A.Hom B) (U : Sh S)
    (h : ∀ p, U p → Bijective (f.app p)) (i : ℤ) :
    Bijective (f.HOn U i) :=
  (f.single 0).qiso_onCochains U (fun p x => Cx.Hom.qiso_of_bijective _ fun j =>
    ⟨Cx.single.map_f_injective 0 j _ (h p x).1, Cx.single.map_f_surjective 0 j _ (h p x).2⟩) i

lemma Hom.bijective_H (f : A.Hom B) (h : ∀ p, Bijective (f.app p)) (i : ℤ) :
    Bijective (f.H i) :=
  f.bijective_HOn _ (fun p _ => h p) i

/-! ## Low connecting homomorphism -/

attribute [local implicit_reducible] Sh.const

end OAI.NumberTheory.Transcendence.AbSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Cohom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology for sheaves of modules

Wrappers around the `AbSh` cohomology API; `M.H i` is `M.ab.H i`.
Use `letI := M.scalar α`, where `α : A →+* R.Sections`, to get a module
structure over `A` (also on `M.HOn U i`).

Maps on cohomology are additive homs by default; see also `HLinear`,
`HOnLinear`. For long exact sequences see `ShortExact`.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

/-! ### Finite direct sums -/

/-! ### Isomorphisms -/

lemma Hom.bijective_H (u : M.Hom M') (h : ∀ p, Bijective (u p)) (i : ℤ) :
    Bijective (u.H i) :=
  u.ab.bijective_H h i

/-! ### Exact sequences -/

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Slice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slice invariance

Invariance of discontinuous data for an arrow is enough to get
invariance of cochains for pieces bijective on total points.

Given `Piece.IsSlice`, invariance of stalks implies invariance of
data, ordinary and Godement sections, and resolution. We also get
quasi-isomorphism versions for cochains.
-/

section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh.Arrow

variable {S : Site} {T : Site}
variable {A : CxSh T} {B : CxSh S}
variable {U : Sh T} {V : Sh S}
variable (u : A.Arrow B) {k : Sh.Piece u.base U V}

lemma qisoLE_onCochains_of_slice (hk : k.IsSlice) {n : ℤ}
    (h : ∀ p, V p → (u.app p).QisoLE n) : (u.onCochains k).QisoLE n := by
  rw [onCochains_factorPull]
  exact (u.hom.qisoLE_onCochains V h).comp
    ((Cx.Hom.qiso_of_bijective _
      ((u.base.isPull_pullCxArrow A).onCochains_of_slice hk)).qisoLE n)

lemma qiso_onCochains_of_slice (hk : k.IsSlice)
    (h : ∀ p, V p → (u.app p).Qiso) : (u.onCochains k).Qiso :=
  fun i => u.qisoLE_onCochains_of_slice hk (fun p x => (h p x).qisoLE i) i le_rfl

end OAI.NumberTheory.Transcendence.CxSh.Arrow
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct-image and slice criteria for cohomology

* The `IsPush` condition on arrows of (complexes of) sheaves, via
  `Geom.IsPush` on sheets. Thus `IsPush` says that the arrow identifies
  its source with the (termwise) direct image.
* The induced map on cohomology is bijective if there is a basis over
  whose preimages the target is acyclic, or along a closed embedding.
* Consequently the same holds for sheaves of modules.
* Also slice wrappers. On spaces, the slice criterion of `Geo.Topos.Slice`
  is equivalent to homeomorphism on the étalé spaces via `k.etaleMap`.
  This gives the `TopSite.LocalSlice` assembly step.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

section General

variable {S T : Site}

variable {U : Sh S} {V : Sh T}

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T}

lemma qiso_onCochains_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) :
    (u.onCochains k).Qiso := by
  apply ((B.augment_qiso hb).onCochains V).cancel_left
  rw [← Radjoint_onCochains]
  exact (u.base.Rcounit_qiso_onCochains hb k hk).comp (h.onCochains U)

lemma qisoRg_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso) : u.rg.Qiso :=
  u.qiso_onCochains_of_Radjoint hb h (.unit _ _) (fun _ => bijective_id)

lemma IsPush.qiso_rg {u : A.Arrow B} (h : u.IsPush)
    (hb : B.BoundedBelow) (hp : (u.base.pushToR B).Qiso) : u.rg.Qiso :=
  u.qisoRg_of_Radjoint hb (h.qiso_Radjoint hp)

end CxSh.Arrow

namespace AbSh

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

lemma Arrow.IsPush.bijective_H (h : u.IsPush) (hb : B.AcyclicFor u.base) (i : ℤ) :
    Bijective (u.H i) :=
  (h.single 0).qiso_rg (single.boundedBelow B 0) hb i

end AbSh

namespace ModSh

variable {R : RingSh S} {P : RingSh T} {f : Geom T S}
variable {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P}
variable {u : Map φ M N}

lemma Map.IsPush.bijective_H (h : u.IsPush) (hn : N.AcyclicFor f) (i : ℤ) :
    Bijective (u.H i) :=
  h.arrow.bijective_H hn i

end ModSh

end General

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Acyclicity over a topological space -/

/-! ### Closed embeddings -/

variable {f : Geom (TopSite Y) (TopSite X)}
variable {B : CxSh (TopSite Y)} {B' : CxSh (TopSite Y)}
variable {A : CxSh (TopSite X)}

lemma ModSh.Map.IsPush.bijective_H_closed
    {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)} {φ : RingSh.Map f R P}
    {M : ModSh R} {N : ModSh P} {u : Map φ M N} (h : u.IsPush)
    (hf : IsClosedEmbedding f) (i : ℤ) :
    Bijective (u.H i) :=
  h.bijective_H (N.ab.acyclicFor_closed hf) i

/-! ### Slice invariance on spaces -/

/-! ### Restricting to opens -/

namespace AbSh.Arrow

section
variable {S T : Site}
variable {M : AbSh S} {N : AbSh T}
variable {U : Sh S} {V : Sh T}

lemma bijective_HOn_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) (i : ℤ) :
    Bijective (u.HOn k i) :=
  (u.single 0).qiso_onCochains_of_slice hk (fun p x =>
    Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨Cx.single.map_f_injective _ _ _ (h p x).1, Cx.single.map_f_surjective _ _ _ (h p x).2⟩) i

lemma acyclicOn_iff_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) :
    M.AcyclicOn U ↔ N.AcyclicOn V := by
  constructor
  · intro hm i hi; have := hm i hi
    exact (u.bijective_HOn_of_slice hk h i).2.subsingleton
  · intro hn i hi; have := hn i hi
    exact (u.bijective_HOn_of_slice hk h i).1.subsingleton

end

variable {M : AbSh (TopSite X)} {N : AbSh (TopSite Y)}
variable {U : Opens X}

lemma acyclicOn_iff_open (u : M.Arrow N)
    (hf : IsOpenEmbedding u.base) (hs : Set.range u.base = (U : Set X))
    (hu : ∀ y, Bijective (u.app y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.acyclicOn_iff_of_slice
    (u.base.isSlice_pieceOpen (fun y => hs.le (Set.mem_range_self y)) hf hs.ge)
    (fun p _ => hu p)

end AbSh.Arrow

lemma ModSh.Map.acyclicOn_iff_open {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)}
    {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P} {U : Opens X}
    (u : Map φ M N) (hf : IsOpenEmbedding f) (hs : Set.range f = (U : Set X))
    (hu : ∀ y, Bijective (u y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.arrow.acyclicOn_iff_open hf hs hu

end Top
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Affine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Acyclicity and bounds for quasi-coherent modules

* `QC.AffineModel.acyclic` for sheaves of the explicit affine form.
* `ModSh.QC.acyclic`, `acyclicOn` on a scheme.
* `CxSh.intoCochains_qiso_affine` for termwise quasi-coherent complexes.
* Compatibility with direct image along affine morphisms.
* Tools for vanishing on open covers; cohomological dimension bounds
  for quasi-coherent modules on qcqs schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory

section
variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A] {D : Type*} [AddCommGroup D] [Module A D]
variable {p : X ≃ₜ PrimeSpectrum A}
variable {F : AbSh (TopSite X)} [∀ x, Module A (F.stalk x)]
variable {i : ∀ x, D →ₗ[A] F.stalk x}

variable {R : RingSh (TopSite X)} {M : ModSh R} {U : Opens X}

lemma ModSh.SecModels.acyclicOn (h : M.SecModels U) (w : R.AffineData U) :
    M.AcyclicOn ((TopSite X).yon U) := by
  apply ((Map.pull (TopSite.subtype U) M).acyclicOn_iff_open
    U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun _ => bijective_id)).mpr
  let G := ((TopSite.subtype U).pullMod M).ab
  let : ∀ x, Module (R.Sec U) (G.stalk x) := M.germModule U
  exact OAI.NumberTheory.Transcendence.QC.AffineModel.acyclic
    (F := G) (i := M.germLinear U) (Models.affineModel h w)

end

/-! ### Schemes -/

section
variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {U : X.Opens}

lemma ModSh.acyclicOn_affine (hU : IsAffineOpen U) (h : ∀ x ∈ U, M.QCAt x) :
    M.AcyclicOn ((TopSite X).yon U) :=
  ((secModels_iff_qcAt hU).mpr h).acyclicOn hU.affineData

lemma ModSh.QC.acyclicOn (h : M.QC) (hU : IsAffineOpen U) :
    M.AcyclicOn ((TopSite X).yon U) :=
  acyclicOn_affine hU fun x _ => h x

end

/-! ### Mayer–Vietoris tools on opens of spaces -/

/-! ### A uniform dimension bound for qcqs schemes -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Plane
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective-space chart sections

We get the Laurent coefficient model for line bundle twists on projective
space, by
* showing that on each chart/intersection, sections are spanned by the
  expected monomials (`Plane.span_eq`), via clearing denominators and
  polynomial generation on individual charts;
* showing that on the full intersection these monomials are linearly
  independent (`Plane.independent`), by evaluation at the universal unit
  tuple over a Laurent polynomial ring.

`Plane.cover` packages this for the abstract Čech calculation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC


variable {ι : Type} [Fintype ι]

open Cech CategoryTheory Limits AlgebraicGeometry
open PSpace

namespace Plane

variable (A : Type) [CommRing A]

variable {A} {s : Finset ι} {d : ℤ} {x : space A ι}


variable (A)

attribute [local instance] scalar


variable {A}

variable (A)

attribute [local instance] separated compact

/-! Clear poles with a power of the product `X_s`. -/

variable {A} [Nonempty ι]


variable (A)
open Multiplicative

omit [Nonempty ι] in
lemma good (d : ℤ) : Good (U A) (sheaf A ι d) :=
  ⟨iSup_relChart _, fun s hs => ((twistLine A ι ^ d).qc).acyclicOn (affine_inter A s hs)⟩

def cover (A ι : Type) [CommRing A] [Fintype ι] [Nonempty ι] (d : ℤ) :
    LaurentCover (U A) (sheaf A ι d) A d where
  good := good A d
  inj s hs := restrict_injective A s hs d
  coeff := Finsupp.lcoeFun.comp (basis A d).repr.toLinearMap
  injective _ _ h := (basis A d).repr.injective (Finsupp.ext (congrFun h))
  mono := mono A
  coeff_mono e e' := by
    change (basis A d).repr (mono A e) e' = _
    classical
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  positive i z := by
    refine ⟨(basis A d).repr.symm (((basis A d).repr z).filter (fun e => 0 ≤ e i)),fun e => ?_⟩
    change (basis A d).repr _ e = _
    rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]; rfl

  range_iff s hs z := by
    change z ∈ (restrictL A s d).range ↔ ∀ e, (basis A d).repr z e ≠ 0 → _
    rw [range_restrict A s hs, Module.Basis.mem_span_image]
    simp [Set.subset_def]

end Plane
end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_PSpaceProof
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twist cohomology and duality

Proof of `PSpaceCohom` by the Laurent coefficient model. We identify
the section basis with polynomial monomials; via multiplication, the
negative-exponent basis of top cohomology pairs with the section basis
of the complementary twist, by the top residue coefficient calculation
and Čech naturality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


namespace QC
open CategoryTheory Limits AlgebraicGeometry
open Cech

variable {ι : Type} [Fintype ι]

namespace Plane

attribute [local instance] scalar

variable (A : Type) [CommRing A]

section Polynomial
open MvPolynomial

variable (ι)


variable [Nonempty ι]

lemma polyMon_basis (d : ℕ) (w : weights ι d) :
    twistPoly A ι d (polyMon ι A d w) = (cover A ι d).stdBasis (expStd ι d w) := by
  let L := cover A ι d
  apply fromGlobal_injective L.good.cover L.inj
  rw [L.std_restrict]
  ext x
  change PSpace.poly (monomial w.val (1 : A)) x =
    mon (fun i => coord A i x) (fun i => w.val i)
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Finset.prod_apply]
  simp [mon, coord]

lemma poly_bijective (d : ℕ) : Bijective (twistPoly A ι d) := by
  let f : homogeneousSubmodule ι A d →ₗ[A] (sheaf A ι d).Sections := twistPoly A ι d
  let b := (cover A ι d).stdBasis
  have eq : ⇑f ∘ polyMon ι A d = ⇑b ∘ expStd ι d :=
    funext (polyMon_basis ι A d)
  change Bijective f
  constructor
  · apply LinearMap.injective_of_linearIndependent (polyMon_span ι A d)
    rw [eq]
    exact b.linearIndependent.comp _ (expStd_bijective ι d).1
  · rw [← LinearMap.range_eq_top, ← Submodule.map_top, ← polyMon_span,
      Submodule.map_span, ← Set.range_comp, eq, Set.range_comp,
      (expStd_bijective ι d).2.range_eq, Set.image_univ, b.span_eq]

end Polynomial

section Duality
open scoped Classical

variable (ι)

variable [Nontrivial ι]

variable [LinearOrder ι]

/-- Top residue coefficient at the all-(-1) monomial. -/
def trace : (twistLine A ι).Trace (planeSections A ι) (dim ι) (kdeg ι) :=
  (cover A ι (kdeg ι)).negBasis.coord (minusOne ι)

lemma trace_mono (e : Exp ι (kdeg ι)) :
    trace ι A ((good A _).residue (mono A e)) =
      if (minusOne ι).val = e then 1 else 0 := by
  exact ((cover A ι _).neg_repr (mono A e) (minusOne ι)).trans ((cover A ι _).coeff_mono e _)


variable {ι}

lemma mul_basis_residue (d b : ℤ) (e : Exp ι d) (j : Exp.StdIndex ι (b - d))
    (t : Exp ι b) (ht : t.val = j.val.val + e.val) :
    ((twistLine A ι).powMul d b ((cover A ι _).stdBasis j)).H (dim ι)
      ((good A d).residue (mono A e)) =
      (good A b).residue (mono A t) := by
  let y := (cover A ι _).stdBasis j
  let f := (twistLine A ι).powMul d b y
  have h := (good A d).residue_nat (good A b) f.ab.arrow (fun _ => le_rfl) (mono A e)
  rw [f.ab.arrow_H] at h
  refine h.trans (congrArg _ ?_)
  ext x hx
  change f x (raw A e.val x) = raw A t.val x
  have hy : y x () = raw A j.val.val x :=
    congrArg (fun s => s x hx) ((cover A ι _).std_restrict j)
  rw [ht, raw_add hx.down _ _ (by simp) (by simp)]
  exact (LineBundle.powMul_apply ..).trans (congrArg (· * raw A e.val x) hy)


variable (ι)

set_option maxHeartbeats 600000 in
lemma dualizing :
    (twistLine A ι).IsDualizing (planeSections A ι) _ _ (trace ι A) := by
  intro d
  let b := kdeg ι
  let g : (sheaf A ι d).H (dim ι) →ₗ[A] Module.Dual A (sheaf A ι (b - d)).Sections :=
    (twistLine A ι).powDual _ _ _ (trace ι A) d
  refine dual_basis A (cover A ι d).negBasis (cover A ι _).stdBasis (complement ι d) g ?_
  intro i j
  rw [(cover A ι d).negBasis_apply]
  let t : Exp ι b :=
    ⟨j.val.val + i.val.val, by
      simp [Finset.sum_add_distrib, j.val.sum, i.val.sum, b]⟩
  refine (congrArg (trace ι A) (mul_basis_residue A d b i.val j t rfl)).trans ?_
  rw [trace_mono]
  refine if_congr ?_ rfl rfl
  rw [Subtype.ext_iff, Exp.ext_iff, Exp.ext_iff, funext_iff, funext_iff]
  exact forall_congr' fun k =>
    show -1 = j.val k + i.val k ↔ j.val k = -1 - i.val k by omega

lemma duality :
    (twistLine A ι).HasDuality (planeSections A ι) (dim ι) (kdeg ι) :=
  ⟨_,dualizing ι A⟩

end Duality

end Plane

namespace Plane

attribute [local instance] scalar

theorem twist_cohom (A ι : Type) [CommRing A] [Finite ι] : TwistCohom A ι := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  cases isEmpty_or_nonempty ι
  · have h0 : Nat.card ι = 0 := by simp
    exact {
      finite := fun d n => by
        change Module.Finite A ((sheaf A ι d).H n)
        have := (good A (ι := ι) d).empty n
        infer_instance
      vanish := fun d n _ _ => (good A d).empty n
      poly := by omega
      duality := by omega }
  exact {
    finite := fun d n => (cover A ι d).finite n
    vanish := fun d _ h₀ hn => (cover A ι d).vanish (h₀ Nat.card_pos) (hn Nat.card_pos)
    poly := fun _ => poly_bijective ι A
    duality := fun h => by
      rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial] at h
      exact duality ι A }

end Plane

end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Projective
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness on projective schemes

* Projective-space bound from finite Čech.
* Resolve coherents by finite sums of a high negative power of
  the ample line.
* Downward induction with the twist calculation.
* Closed immersion pushforward.

Usage: e.g. `FiniteFor.sections (finite_projective f) hm` for finiteness
of sections. Use namespace functions rather than the dot-notation style in
the interface doc (the implicit binder in `FiniteFor` interferes).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits AlgebraicGeometry

open ModSh

namespace QC

namespace Plane


variable (A ι : Type) [CommRing A] [Finite ι]

variable {A ι} {M : ModSh (space A ι).𝒪}

lemma good_qc (hM : M.QC) : Cech.Good (U A) M.ab :=
  letI := Fintype.ofFinite ι
  ⟨PSpace.iSup_relChart _, fun s hs => hM.acyclicOn (affine_inter A s hs)⟩

variable (A ι) [IsNoetherianRing A]

variable {A ι}

theorem finite_step (n : ℤ)
    (h : ∀ K : ModSh.{0,0,0} (space A ι).𝒪, K.FP →
      letI := K.scalar (planeSections A ι)
      Module.Finite A (K.H (n+1)))
    (hM : M.FP) :
    letI := M.scalar (planeSections A ι)
    Module.Finite A (M.H n) := by
  have := locally_noetherian A ι
  obtain ⟨d, k, K, u, p, e, hk⟩ := (ample A ι).resolution_step hM
  let α := planeSections A ι
  let D (_ : Fin k) := twistModule A ι d
  let := (twistModule A ι d).scalar α
  have := (twist_cohom A ι).finite d n
  let := M.scalar α
  let := K.scalar α
  let := (ModSh.pi D).scalar α
  exact Cx.finite_middle (p.HLinear α n) (e.connLinear α rfl) (e.les.right rfl)
    (Module.Finite.equiv (piHLinear D α n).symm) (h _ hk)

end Plane

namespace Plane

variable (A ι : Type) [CommRing A] [Finite ι] [IsNoetherianRing A]

theorem finite_small (n : ℤ) :
    ∀ M : ModSh.{0,0,0} (space A ι).𝒪, M.FP →
      letI := M.scalar (planeSections A ι)
      Module.Finite A (M.H n) := by
  induction n using descend (Nat.card ι) with
  | h n hn =>
    intro M hm
    let := M.scalar (planeSections A ι)
    have := (good_qc hm.qc).vanish n hn
    infer_instance
  | s n ih => exact fun _ => finite_step n ih

theorem finiteFor : FiniteFor (planeSections A ι) ModSh.FP := by
  intro M hm
  let := M.scalar (planeSections A ι)
  exact ⟨⟨0, fun _ => M.H_neg⟩,
    ⟨Nat.card ι, fun n e => (good_qc hm.qc).vanish n e.le⟩,
    fun n => finite_step n (finite_small _ _ _) hm⟩

end Plane


universe u
variable {X Y : Scheme.{0}} {A : Type} [CommRing A]

theorem FiniteFor.closed {f : Y ⟶ Sp A} [IsLocallyNoetherian Y]
    (h : FiniteFor f.spSections (ModSh.FP : ModSh.{0,0,u} _ → Prop))
    (i : X ⟶ Y) [IsClosedImmersion i] :
    FiniteFor (i ≫ f).spSections (ModSh.FP : ModSh.{0,0,u} _ → Prop) := by
  intro M hm
  let N := i.map𝒪.pushMod M
  let := N.scalar f.spSections
  let := M.scalar (i ≫ f).spSections
  have e : i.map𝒪.LiesOver (RingHom.id A) f.spSections (i ≫ f).spSections :=
    (i.comp_spSections f).symm
  exact (h (hm.pushMod i)).of_surjective id injective_id
    ((i.map𝒪.counitMod M).HLinear e)
    (fun n => ((i.map𝒪.isPush_counitMod M).bijective_H_closed
      (IsClosedImmersion.isClosedEmbedding i) n).2)

theorem finite_projective [IsNoetherianRing A] (f : X ⟶ Sp A) [IsProjective f] :
    FiniteFor f.spSections ModSh.FP := by
  obtain ⟨ι, _, g, _⟩ := IsProjective.embedding (f := f)
  have := Plane.locally_noetherian A ι
  rw [← prod.lift_fst f g]
  intro M hm
  exact FiniteFor.closed (Plane.finiteFor A ι) (prod.lift f g) hm

end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_Proper_SerreVanishing
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A form of Serre vanishing for projective space twists

Also, a relative version for direct images along projective
morphisms. This is in preparation for extending coherent
cohomology finiteness from `Geo.QC` to proper schemes.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Function Filter

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper

open ModSh

universe u

/-! ## Serre vanishing -/

namespace Twists

open QC

variable {A ι : Type} [CommRing A] [Finite ι]

open Plane

lemma pi_vanish (d : ℤ) (k : ℕ) (i : ℤ) (hi : 0 < i) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + d) :
    Subsingleton (((ModSh.pi fun _ : Fin k => twistModule A ι d).twist
      ((twistLine A ι)^n)).H i) := by
  let T := twistLine A ι
  have hv : Subsingleton (((twistModule A ι d).twist (T^n)).H i) := by
    change Subsingleton (((T^n * T^d).toMod).H i)
    rw [← zpow_natCast, ← zpow_add]
    exact (twist_cohom A ι).vanish ((n : ℤ) + d) i (by omega) (by omega)
  let M (_ : Fin k) := twistModule A ι d
  let N (j) := (M j).twist (T^n)
  have (j : Fin k) : Subsingleton ((N j).H i) := hv
  let p : ((ModSh.pi M).twist (T^n)).Hom (ModSh.pi N) :=
    ModSh.Hom.pi fun j => (ModSh.proj M j).twist (T^n)
  exact ((ModSh.piH N i).injective.comp
    (p.bijective_H (fun _ => bijective_id) i).injective).subsingleton

variable [IsNoetherianRing A]

lemma step (i : ℤ)
    (ih : 0 < i+1 → ∀ {K : ModSh.{0,0,0} (space A ι).𝒪}, K.FP →
      ∀ᶠ n : ℕ in atTop, Subsingleton ((K.twist ((twistLine A ι)^n)).H (i+1)))
    (hi : 0 < i) {M : ModSh (space A ι).𝒪} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι)^n)).H i) := by
  have := locally_noetherian A ι
  obtain ⟨d, k, K, u, p, exactSeq, hk⟩ := (ample A ι).resolution_step hM
  filter_upwards [ih (by omega) hk, eventually_ge_atTop (-d).toNat] with n hn nd
  let L := (twistLine A ι)^n
  have := pi_vanish (A := A) (ι := ι) d k i hi n (by omega)
  have ex : ModSh.ShortExact (u.twist L) (p.twist L) :=
    ⟨exactSeq.inj, exactSeq.exact, exactSeq.surj⟩
  exact Cx.zero_of_exact_zero (ex.les.right (i := i) rfl) this hn

lemma vanishing_small (i : ℤ) :
    0 < i → ∀ {M : ModSh.{0,0,0} (space A ι).𝒪}, M.FP →
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι)^n)).H i) := by
  induction i using descend (Nat.card ι : ℤ) with
  | h i hi =>
    intro _ M hM
    exact Eventually.of_forall fun _ => (good_qc (hM.twist _).qc).vanish i hi
  | s i hi => exact step i hi

lemma vanishing_space {M : ModSh (space A ι).𝒪} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((twistLine A ι)^n)).ab.Acyclic := by
  have : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Ioo 0 (Nat.card ι : ℤ),
      Subsingleton ((M.twist ((twistLine A ι)^n)).H i) :=
    (eventually_all_finite (Set.finite_Ioo ..)).mpr fun _ hi =>
      step _ (vanishing_small _) hi.1 hM
  filter_upwards [this] with n hn
  intro i hi
  rcases lt_or_ge i (Nat.card ι : ℤ) with h|h
  · exact hn i ⟨hi,h⟩
  exact (good_qc (hM.twist _).qc).vanish i h

variable {X : Scheme.{0}} {M : ModSh X.𝒪}

lemma vanishing_closed (j : X ⟶ space A ι) [IsClosedImmersion j] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((j.lineMap (twistLine A ι))^n)).ab.Acyclic := by
  have := locally_noetherian A ι
  filter_upwards [vanishing_space (hM.pushMod j)] with n hn
  have hj := IsClosedImmersion.isClosedEmbedding j
  have hp := j.map𝒪.isPush_counitMod M
  have hp' : ((j.map𝒪.counitMod M).twist ((twistLine A ι)^n)).IsPush := by
    rw [ModSh.Map.isPush_iff_isClosedEmbedding hj] at hp ⊢
    exact hp
  rw [← map_pow]
  intro i hi
  have := hn i hi
  exact (hp'.bijective_H_closed hj i).surjective.subsingleton

variable {Y : Scheme.{0}} [IsLocallyNoetherian Y]
  (f : X ⟶ Y) (g : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift f g)]

include f

lemma vanishing_affine [IsAffine Y] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((g.lineMap (PSpace.O1 ι))^n)).ab.Acyclic := by
  let A := Γ(Y, ⊤)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨⊤, isAffineOpen_top _⟩
  let j : X ⟶ space A ι := prod.lift f g ≫ prod.map Y.isoSpec.hom (𝟙 _)
  have hj : j ≫ prod.snd = g := by rw [show j = _ ≫ _ from rfl, Category.assoc, prod.map_snd,
    Category.comp_id, prod.lift_snd]
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (_ ≫ _))
  rw [← hj, Scheme.Hom.comp_lineMap]
  exact vanishing_closed j hM

end Twists

/-! ## Twisting to compare to the direct image -/

open QC.Cech

/-! ## Coherence of projective pushforward in degree zero -/

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_RestrictionInequalities
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Function
open ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}

section

variable (π : X ⟶ Sp k) {F G H : ModSh.{0, 0, 0} X.𝒪}

theorem finite_S [IsProjective π] (hf : F.FP) : Module.Finite k (S π F) :=
  QC.FiniteFor.sections (QC.finite_projective π) hf

variable [IsProjective π]

theorem h0_shortExact {u : F.Hom G} {p : G.Hom H} (h : ShortExact u p)
    (hg : G.FP) (hh : H.FP) :
    0 ≤ h0 π G - h0 π F ∧ h0 π G - h0 π F ≤ h0 π H ∧
    (F.Acyclic → h0 π G - h0 π F = h0 π H) := by
  have := finite_S π hg
  have := finite_S π hh
  have e : Exact u.sections p.sections := by
    intro x
    rw [← H.hZero.injective.eq_iff, map_zero, ← Hom.H_hZero, h.les.mid 0]
    unfold Set.range
    change (∃ a, _) ↔ _
    rw [F.hZero.surjective.exists]
    simp_rw [Hom.H_hZero, G.hZero.injective.eq_iff]
    rfl
  have e' : Exact (map π u) (map π p) := e
  have hi : Injective (map π u) := by
    change Injective u.sections
    intro s t hst
    ext x
    exact h.inj x (congrArg (fun a => a.app x ()) hst)
  have hr : h0 π G - h0 π F = (Module.finrank k (map π p).range : ℤ) := by
    rw [h0, h0, ← (map π p).finrank_range_add_finrank_ker,
      e'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, Nat.cast_add, add_sub_cancel_right]
  rw [hr, h0]
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Submodule.finrank_le _), fun ha => ?_⟩
  rw [LinearMap.range_eq_top.mpr (show Surjective (map π p) from h.surjective_sections ha),
    finrank_top]

end

variable (π : X ⟶ Sp k) {L B : X.Line}

variable {j : Y ⟶ X} {s : X.Raw}

namespace Cut

variable [IsClosedImmersion j] (hc : Cut j B s)
include hc

theorem restriction [IsProjective π] (L : X.Line) :
    0 ≤ hd π L - hd π (L / B) ∧
      hd π L - hd π (L / B) ≤ hd (j ≫ π) (j.lineMap L) ∧
      ((L / B).toMod.Acyclic → hd π L - hd π (L / B) = hd (j ≫ π) (j.lineMap L)) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨_, h⟩ := hc.ses L
  rw [hd, hd, hd, ← h0_push]
  exact h0_shortExact π h L.fp (resMod_fp j L)

end Cut

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ZeroDivisorDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree of the zero divisor

On an integral projective curve (possibly singular), identify the degree of
the zero divisor of a nonzero section with the dimension of the space of
sections of any line on the zero scheme.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped ENat

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

/-- Dimension over a finite scheme. Cf. also
`Transcendence.Geo.Scheme.FlatRank` (formula for morphism rank). -/
theorem hd_discrete [Finite X] [DiscreteTopology X] (π : X ⟶ Sp k)
    [IsProjective π] (L : X.Line) :
    hd π L = ((∑ᶠ x : X, (Module.length (X.Os x) (X.Os x)).toNat : ℕ) : ℤ) := by
  let := Fintype.ofFinite X
  let (x : X) := ((Pi.evalRingHom X.Os x).comp π.spCoord).toAlgebra
  let e : S π L.toMod ≃ₗ[k] (∀ x, X.Os x) :=
    { toFun := fun (s : L.toMod.Sections) x => s x ()
      invFun := fun s => L.sectionOfReg s (reg_discrete _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := finite_S π L.fp
  have := Module.Finite.equiv e
  have (x : X) : Module.Finite k (X.Os x) :=
    Module.Finite.of_surjective _ (LinearMap.proj_surjective (R := k) (φ := X.Os) x)
  rw [hd, h0, e.finrank_eq, Module.finrank_pi_fintype, finsum_eq_sum_of_fintype]
  simp only [length_eq_local k, ENat.toNat_natCast]

variable {j : Y ⟶ X} [IsClosedImmersion j] {B : X.Line} {s : X.Raw}

namespace Cut

variable (hc : Cut j B s)
include hc

variable (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 1)
include π hdim

theorem hd_eq_zeros (L : Y.Line) : hd (j ≫ π) L = zeros s := by
  obtain ⟨_, _⟩ := hc.discrete π hdim
  have := IsProjective.of_isClosedImmersion j
  rw [hd_discrete]
  refine congrArg Int.ofNat (Eq.symm ?_)
  change (∑ᶠ x, (vanishing s x).toNat) = _
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range j),
    finsum_mem_range (IsClosedImmersion.isClosedEmbedding j).injective]
  · exact finsum_congr fun y => congrArg ENat.toNat (hc.vanishing_apply y)
  · intro x hx
    rw [← hc.support]
    exact iff_of_true trivial (support_toNat hx)

end Cut

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_CurveDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree on integral curves

* Serre vanishing yields eventual equality for restriction.
* Degree (zeros of section) in terms of dimension-differences.
* Well-definedness and additivity of degree.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {A B L : X.Line}

theorem acyclic_of_iso (e : A.Isomorphic B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  obtain ⟨u, hu⟩ := e
  let g := LineBundle.equivOfPrincipal u hu
  intro n hn
  have := ha n hn
  exact (g.toHom.bijective_H (fun x => (g.stalk x).bijective) n).surjective.subsingleton

variable {π : X ⟶ Sp k} [IsProjective π]

theorem vanishing_high (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, (A ^ n * L).toMod.Acyclic := by
  have := IsProjective.isProper π
  obtain ⟨ι, _, g, _, e⟩ := ha.exists_closed
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (PeriodRelations.Proper.Twists.vanishing_affine π g L.fp)
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n hn
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), zpow_natCast]
  exact acyclic_of_iso ((e.pow _).mul (.refl L)) (hm _ (by omega))

/-- Restriction inequality is sharp in high twists. -/
theorem Cut.eventually {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw}
    (hc : Cut j B s) (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * L) - hd π (A ^ n * L / B) =
      hd (j ≫ π) (j.lineMap (A ^ n * L)) := by
  filter_upwards [vanishing_high ha (L / B)] with n hn
  exact (hc.restriction π _).2.2 (by rwa [mul_div_assoc])

section

variable [IsIntegral X]

variable (π)
include π

variable [IsAlgClosed k] (hdim : topologicalKrullDim X = 1)
include hdim

theorem eventually_zeros (ha : A.IsVeryAmple π) (M : X.Line)
    {s : X.Raw} (hs : B.Reg s) (hne : ∀ x, s x ≠ 0) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * B) - hd π (A ^ n * M) = zeros s := by
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs
    (fun e => hne Classical.ofNonempty (congrFun e _))
  filter_upwards [hc.eventually ha (M * B)] with n hn
  rwa [hc.hd_eq_zeros π hdim.le, ← mul_assoc, mul_div_cancel_right] at hn

theorem eventually_isDegree (ha : A.IsVeryAmple π) (M : X.Line)
    {d : ℤ} (h : IsDegree L d) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = d := by
  obtain ⟨N, _, _, hs, hs', ht, ht', rfl⟩ := h
  filter_upwards [eventually_zeros π hdim ha M hs hs',
    eventually_zeros π hdim ha (M * L) ht ht'] with n h₁ h₂
  rw [← mul_assoc] at h₁ h₂
  omega

/-- Difference of dimensions equals degree, for large twist. -/
theorem eventually_degree (ha : A.IsVeryAmple π) (M L : X.Line) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = degree L :=
  eventually_isDegree π hdim ha M (degree_spec π L)

theorem degree_mul (L B : X.Line) : degree (L * B) = degree L + degree B := by
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := (((eventually_degree π hdim ha 1 L).and
    (eventually_degree π hdim ha L B)).and (eventually_degree π hdim ha 1 (L * B))).exists
  rw [mul_one] at h₁ h₃
  rw [← h₁, ← h₂, ← h₃, ← mul_assoc]
  omega

end

section

variable [IsAlgClosed k] (π)
include π

theorem degrees_mul (L B : X.Line) :
    degrees (L * B) = degrees L + degrees B := by
  funext t
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  rw [Pi.add_apply, degrees, degrees, degrees, map_mul,
    degree_mul (t.i ≫ π) t.dim, Int.cast_add]

theorem numClass_mul (L B : X.Line) :
    numClass (L * B) = numClass L + numClass B :=
  Subtype.ext (degrees_mul π L B)

def numHom (π : X ⟶ Sp k) [IsProjective π] :
    Additive X.Line →+ NOne X :=
  AddMonoidHom.mk' (fun L => numClass L.toMul) (fun _ _ => numClass_mul π _ _)

end

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end


