-- Prove2me | Definitions.hex_b3.hex_2f.Def_OAIQ845VU018
-- name    : OAIQ845VU018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T06:15:28.362131+00:00
-- url     : https://prove2.me/theorems/b32f52f1-8651-543f-8188-8c1f3ba546c5
-- title:
--   Definitions bundle OAIQ845VU018 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1761 declarations of OpenAI's Lean: 1691 definitions, 14 inductive types or structures, 7 instances, 48 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.samples`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.shift`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.upgrade`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fee`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.logArch`, `OAI.NumberTheory.Transcendence.Resolution.start`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Cashable`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.grid`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.reserve`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.ruler`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.setEdge`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.wipe`, `OAI.NumberTheory.Vojta.Geometry.AdelicMetric.quotient`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.desc`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.field`, `OAI.NumberTheory.Vojta.Geometry.AlgPoint.fromResidue`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.UnitAt`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.jacobian`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Witness`, `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ultrahom`, `OAI.NumberTheory.Vojta.Geometry.CanonicalSpec`, `OAI.NumberTheory.Vojta.Geometry.ChartGeneratorThm`, `OAI.NumberTheory.Vojta.Geometry.Flag.cost`, `OAI.NumberTheory.Vojta.Geometry.Flag.line`, `OAI.NumberTheory.Vojta.Geometry.HeightSpec`, `OAI.NumberTheory.Vojta.Geometry.InvariantTheory.GoodContract`, `OAI.NumberTheory.Vojta.Geometry.InvariantTheory.GoodContract.cert`, `OAI.NumberTheory.Vojta.Geometry.IsWeilHeight`, `OAI.NumberTheory.Vojta.Geometry.QEff`, `OAI.NumberTheory.Vojta.Geometry.ReductionModel.cap`, `OAI.NumberTheory.Vojta.Geometry.Ultrafield.bddHeight`, `OAI.NumberTheory.Vojta.Geometry.Ultrafield.cheap`, `OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.quotient`, `OAI.NumberTheory.Vojta.Geometry.Volume.h0`, `OAI.NumberTheory.Vojta.Geometry.Volume.sections`, `OAI.NumberTheory.Vojta.Geometry.WeilFacts`, `OAI.NumberTheory.Vojta.Geometry.WeilTheorem`, `OAI.NumberTheory.Vojta.Geometry.boundarySection` and 1665 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Envelope_Close`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Geo_Resolution_Run`, `Transcendence_Schanuel_TensorHeight_Amplification`, `Transcendence_Schanuel_TensorHeight_Boundary`, `Transcendence_Schanuel_TensorHeight_Weights`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Vojta_Geometry_AlgebraicPoint_FieldOfDefinition`, `Vojta_Geometry_AlgebraicPoint_TruncatedInequality`, `Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound`, `Vojta_Geometry_ArithmeticJacobian_ConjugateSequences`, `Vojta_Geometry_ArithmeticJacobian_FunctionField`, `Vojta_Geometry_ArithmeticJacobian_WitnessExistence`, `Vojta_Geometry_Comparison_WeilHeights`, `Vojta_Geometry_Counting_ContactIndicator`, `Vojta_Geometry_Counting_Model`, `Vojta_Geometry_Counting_Truncation`, `Vojta_Geometry_Height_Archimedean`, `Vojta_Geometry_Height_Center`, `Vojta_Geometry_Height_Formula`, `Vojta_Geometry_Height_Metric`, `Vojta_Geometry_Height_WeilProperties`, `Vojta_Geometry_InvariantTheory_TensorCertificate`, `Vojta_Geometry_LineBundle_Positivity`, `Vojta_Geometry_LineBundle_RationalFunctions`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_Logarithmic_AffineChart`, `Vojta_Geometry_Logarithmic_BoundaryLine`, `Vojta_Geometry_Logarithmic_CanonicalBundle`, `Vojta_Geometry_Logarithmic_CanonicalComparison`, `Vojta_Geometry_Logarithmic_Chart`, `Vojta_Geometry_Logarithmic_LocalGenerator`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_Slope_QuotientSeminorm`, `Vojta_Geometry_Slope_TensorSlopeBound`, `Vojta_Geometry_Ultrafield_BoundedHeight`, `Vojta_Unbounded_LinearForms_Encoding_Existence`, `Vojta_Unbounded_LinearForms_Encoding_SmallQuotient`, `Vojta_Unbounded_LinearForms_JointRadical`, `Vojta_Unbounded_LinearForms_JointRadicalBound`, `Vojta_Unbounded_LinearForms_ProbePlan_Factorization`, `Vojta_Unbounded_LinearForms_ProbePlan_ProbeSavings`, `Vojta_Unbounded_LinearForms_UniformBound`, `Vojta_Unbounded_RamificationMean`, `Vojta_Unbounded_Switch_AsymptoticBounds`, `Vojta_Unbounded_Switch_BoundedHeightField`, `Vojta_Unbounded_Switch_Compactness`, `Vojta_Unbounded_Switch_Evaluation`, `Vojta_Unbounded_Switch_FiniteChartFamily`, `Vojta_Unbounded_Switch_GeneratedJacobianBound`, `Vojta_Unbounded_Switch_LocalComparison`, `Vojta_Unbounded_Switch_LocalInterpolation`, `Vojta_Unbounded_Switch_LocalParameters`, `Vojta_Unbounded_Switch_SpecializationPrecision`, `Vojta_Unbounded_Transfer_ConjugateSequences`, `Vojta_Unbounded_Transfer_GlobalRamification`, `Vojta_Unbounded_Transfer_LimitingCount`, `Vojta_Unbounded_Transfer_LocalRamification`, `Vojta_Unbounded_Transfer_MarkedPrimes`.
--
--   **Imports.** It imports the published bundle `Def_VojtaUnbounded`; the bundles `OAIQ845VU011`, `OAIQ845VU012`, `OAIQ845VU013` and `OAIQ845VU014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU019` and `OAIQ845VU020`; the statements `OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical_s845`, `ec65329_3861_1_102_s845`, `ec65329_3861_1_220_s845`, `ec65329_3861_1_248_s845`, `ec65329_3861_1_258_s845`, `ec65329_3861_1_261_s845`, `ec65329_3861_1_264_s845`, `ec65329_3861_1_274_s845`, `ec65329_3861_1_276_s845`, `ec65329_3861_1_277_s845`, `ec65329_3861_1_278_s845`, `ec65329_3861_1_279_s845`, `ec65329_3861_1_280_s845`, `ec65329_3861_1_281_s845`, `ec65329_3861_1_282_s845`, `ec65329_3861_1_283_s845`, `ec65329_3861_1_284_s845`, `ec65329_3861_1_83_s845`, `ec65329_3861_1_86_s845`, `ec65329_3962_1_1034_s845`, `ec65329_3962_1_1049_s845`, `ec65329_3962_1_144_s845`, `ec65329_3962_1_158_s845`, `ec65329_3962_1_202_s845`, `ec65329_3962_1_215_s845`, `ec65329_3962_1_483_s845`, `ec65329_3962_1_580_s845`, `ec65329_3962_1_593_s845`, `ec65329_3962_1_597_s845`, `ec65329_3962_1_606_s845`, `ec65329_3962_1_607_s845`, `ec65329_3962_1_686_s845`, `ec65329_3962_1_807_s845`, `ec65329_3962_1_887_s845`, `ec65329_3962_1_899_s845`, `ec65329_3962_1_900_s845`, `ec65329_3962_1_901_s845`, `ec65329_3962_1_909_s845`, `ec65329_3962_1_984_s845`, `ec65329_3962_1_987_s845`, `ec65329_3962_1_998_s845` and `ec65329_3962_1_999_s845`; the proofs of `OAI.NumberTheory.ABC.HeightPrice.menu_s845`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep_s845`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_s845`, `OAI.NumberTheory.Vojta.Geometry.exists_resolves_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.of_params_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.listObstruction_s845`, `OAI.NumberTheory.Vojta.Unbounded.rationalJacobianBound_of_jointRadical_s845`, `OAI.NumberTheory.Vojta.Unbounded.relativeJacobianBound_of_rationalJacobian_s845`, `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, `ec65329_3861_1_102_s845`, `ec65329_3861_1_220_s845`, `ec65329_3861_1_248_s845`, `ec65329_3861_1_258_s845`, `ec65329_3861_1_261_s845`, `ec65329_3861_1_264_s845`, `ec65329_3861_1_274_s845`, `ec65329_3861_1_276_s845`, `ec65329_3861_1_277_s845`, `ec65329_3861_1_278_s845`, `ec65329_3861_1_279_s845`, `ec65329_3861_1_280_s845`, `ec65329_3861_1_281_s845`, `ec65329_3861_1_282_s845`, `ec65329_3861_1_283_s845`, `ec65329_3861_1_284_s845`, `ec65329_3861_1_285_s845`, `ec65329_3861_1_83_s845`, `ec65329_3861_1_86_s845`, `ec65329_3962_1_1034_s845`, `ec65329_3962_1_1049_s845`, `ec65329_3962_1_1097_s845`, `ec65329_3962_1_144_s845`, `ec65329_3962_1_158_s845`, `ec65329_3962_1_202_s845`, `ec65329_3962_1_215_s845`, `ec65329_3962_1_483_s845`, `ec65329_3962_1_580_s845`, `ec65329_3962_1_593_s845`, `ec65329_3962_1_597_s845`, `ec65329_3962_1_606_s845`, `ec65329_3962_1_607_s845`, `ec65329_3962_1_686_s845`, `ec65329_3962_1_807_s845`, `ec65329_3962_1_887_s845`, `ec65329_3962_1_899_s845`, `ec65329_3962_1_900_s845`, `ec65329_3962_1_901_s845`, `ec65329_3962_1_909_s845`, `ec65329_3962_1_984_s845`, `ec65329_3962_1_987_s845`, `ec65329_3962_1_998_s845` and `ec65329_3962_1_999_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.WithBotTop
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_a8.hex_6d.Def_OAIQ845VU011
import Definitions.hex_ac.hex_71.Def_OAIQ845VU012
import Definitions.hex_6f.hex_32.Def_OAIQ845VU013
import Definitions.hex_01.hex_8b.Def_OAIQ845VU014

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

end Price

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

lemma admissible_shift {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩

lemma balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl

def scoreSystem : ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scores
  stable hf z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, hT, ht, ?_⟩
    funext p
    rw [Function.comp_apply, score, score, C.balance_shift]
  win := C.win

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

open scoped Classical in
/-- Log-profile extended trivially on empty shapes. -/
def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥

lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)

variable [Finite X]

lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, ite_eq_left h, v.zero, logBot_zero]

lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]

lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, ite_eq_left this, logBot_of_ne_zero hpos.ne']

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

section

def start (I : X.X.IdealSheafData) : Sys X 1 :=
  fun x => ⟨⊥, I.stalk x, bot_le⟩

end

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

set_option maxHeartbeats 50000

variable {K S : Type} [Field K]

variable [Finite S]

def ruler : Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Weights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping words and restricting to nonnegative weights
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

set_option maxHeartbeats 50000

variable {K S : Type} [Field K] {I : Type*}

variable [NumberField K]

def reserve (P : WeightedPrices K S I) (b : I → ℝ)
    (s : Set (GradedTensor K S)) : Submonoid (GradedTensor K S) :=
  Submonoid.closure (s ∩ P.bank b)

def Cashable (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (GradedTensor K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) (issues (reserve P b s) n)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Amplification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Cube
open scoped Classical

set_option maxHeartbeats 50000

variable {K S B : Type} [Field K]

def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}


namespace Route

variable {s : Finset V} {R : Endo V}

section Merge

variable [DecidableEq V]

def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl


end Merge


end Route

namespace Route

def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]

end Route


end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_AlgebraicPoint_FieldOfDefinition
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic points in the headline statements

We use actual scheme-theoretic points with values in an algebraic
closure (or other extension), and the actual intermediate field of
definition, the image of the residue field.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

/-- Field of definition K(x). -/
def field : IntermediateField K Ω where
  carrier := x.val.evalField
  mul_mem' := mul_mem
  add_mem' := add_mem
  inv_mem' := fun _ => inv_mem
  algebraMap_mem' r := by
    apply Scheme.pt.evalField_pt_le π x.val
    rw [x.liesOver, Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
    exact Subfield.subset_closure ⟨r, rfl⟩

lemma defined_iff (E : IntermediateField K Ω) :
    (∃ y : X.pt E, y.map E.val.toRingHom = x.val) ↔ x.field ≤ E := by
  have he : Set.range E.val.toRingHom = E := Subtype.range_coe
  rw [Scheme.pt.exists_map_field_iff, he, ← x.val.coe_evalField]
  rfl

def fromResidue : X.residueField x.support →+* x.field :=
  x.val.evalRes.codRestrict x.field (fun r => ⟨r, rfl⟩)

lemma fromResidue_surjective : Function.Surjective x.fromResidue := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

/-- The point over its field of definition. -/
def desc : X.pt x.field := (X.ptRes x.support).map x.fromResidue

lemma map_desc : x.desc.map x.field.val.toRingHom = x.val := by
  rw [desc, Scheme.pt.map_map]
  exact x.val.ptRes_map_evalRes

lemma desc_over : x.desc.hom ≫ π = Sp.map (algebraMap K x.field) := by
  have : π.pt x.desc = Sp.pt (algebraMap K x.field) := by
    apply Scheme.pt.map_field_injective x.field.val.toRingHom
    dsimp only
    rw [← Scheme.pt.pt_map, x.map_desc, x.liesOver, Sp.pt_map]
    rfl
  exact congrArg Scheme.pt.hom this

instance instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc : IsPreimmersion x.desc.hom := by
  have : IsClosedImmersion (Sp.map x.fromResidue) :=
    IsClosedImmersion.spec_of_surjective _ x.fromResidue_surjective
  rw [desc, Scheme.pt.hom_map]
  infer_instance

variable [Algebra.IsAlgebraic K Ω] [IsSeparated π] [LocallyOfFiniteType π]

instance instFiniteSubtypeMemIntermediateFieldField : Module.Finite K x.field := by
  have hi : IsIntegralHom (x.desc.hom ≫ π) := by
    rw [x.desc_over]
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hi' := IsIntegralHom.of_comp x.desc.hom π
  have hcl : IsClosedImmersion x.desc.hom :=
    .of_isPreimmersion _ x.desc.hom.isClosedMap.isClosed_range
  have h : IsFinite (x.desc.hom ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [x.desc_over] at h
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp h)

instance instNumberFieldSubtypeMemIntermediateFieldField [NumberField K] : NumberField x.field :=
  NumberField.of_module_finite K _

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LineBundle_Positivity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles

We work with actual mathlib schemes in universe zero (fields/rings in `Type`),
using `Transcendence.Geo`'s stalkwise-framed line bundles.
-/

section

open AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

/-- Line bundle with some positive power effective. -/
def QEff (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Eff (L ^ n)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_BoundaryLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Line of a boundary -/

section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

def boundarySection (D : Set X) : X.Raw :=
  cartierSection (boundaryIdeal D)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_CanonicalBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Relative Kähler differentials. -/
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

/-- Relative canonical bundle. Intended hypothesis: smooth of constant
relative dimension. (For example smooth over field with X integral.) -/
def canonical (f : X ⟶ S) : X.Line :=
  (cotangent f).detLine

/-- The line `K_X + D` for a reduced boundary. -/
def logCanonical (f : X ⟶ S) (D : Set X) : X.Line :=
  canonical f * boundaryLine D

/-- Relative logarithmic differentials for the Zariski divisorial log structure.
For use principally with simple normal crossings over a field. -/
def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_AlgebraicPoint_TruncatedInequality
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- Weil height on algebraic points: agrees up to bounded error with
the model formula, evaluated over K(x) at a basis vector. -/
def IsWeilHeight {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProper π]
    (L : X.Line) (h : AlgPoint π (AlgebraicClosure K) → ℝ) : Prop :=
  ∃ (m : LineModel π L) (H : HermitianMetric L) (C : ℝ),
    ∀ x, |h x - cvHeight m H x.desc 1| ≤ C

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dlog Jacobians for function-field coordinates

Preparations for the last step toward Theorem A, obtaining the height
inequality from the number field Jacobian bound.
* Represent function-field elements at varying points converging to the
  generic point.
* Finite atlas of rational functions giving Jacobians which realise frames.
-/

section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {X : Scheme.{0}} [IsIntegral X]

local notation "η" => genericPoint X
local notation "K" => X.Fn

open KaehlerDifferential

/-- A rational function represented by a unit near a given point. -/
def UnitAt (c : X) (a : K) : Prop :=
  ∃ u : X.Rawˣ, X.RegAt c u ∧ X.atGen u = a

variable [CharZero X.Fn]

/-- A common trivialization at the generic point, and finitely many frames
covering `X` represented by dlog Jacobians w.r.t. that trivialization.
Away from `D` the frame can be chosen using only units. -/
structure Atlas (L : X.Line) (D : Set X) where
  n : ℕ
  b : Module.Basis (Fin n) K Ω[K⁄ℚ]
  refFrame : X.Rawˣ
  A : Type
  [finite_A : Fintype A]
  f : A → Fin n → K
  nonzero : ∀ a i, f a i ≠ 0
  frame : A → X.Rawˣ
  ratio : ∀ a, X.RegAt η (refFrame⁻¹.val * (frame a).val) ∧
    X.atGen (refFrame⁻¹.val * (frame a).val) = b.det (fun i => dlog ℚ (f a i))
  cover : ∀ c, ∃ a, L.RegAt c (frame a).val ∧ (c ∉ D → ∀ i, UnitAt c (f a i))

attribute [instance] Atlas.finite_A

namespace Atlas
variable {L : X.Line} {D : Set X} (T : Atlas L D)

instance instNonemptyA : Nonempty T.A := (T.cover η).nonempty

end Atlas

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_ContactIndicator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic properties of the contact indicator. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ (countingBase S) := by
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have flt (v : FinPlace K) : v.abv (f v) < 1 := by
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero]
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    unfold a
    rw [map_prod, Finset.prod_eq_single_of_mem v hv]
    · exact flt v
    · intro w _ h
      exact FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm

  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  intro x hx
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a^i) ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    simp_rw [map_mul, map_pow]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul (v.abv x)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨i, hi⟩ := sx.exists
  have : _root_.IsIntegral ℤ (x * a^i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    by_cases hv : v ∈ S
    · exact hi _ hv
    rw [map_mul, map_pow, aeq v hv, one_pow, mul_one, FinPlace.abv_le_one_iff]
    exact hx _ hv
  let y : 𝓞 K := ⟨_, this⟩
  have e : x = algebraMap (𝓞 K) K y * (a⁻¹)^i := by
    change x = x * _ * _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ anz, one_pow, mul_one]
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_WeilProperties
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Properties of height definitions used elsewhere. -/

section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

/-- Weil height properties. -/
structure HeightSpec : Prop extends CenterSpec where
  finite_price {X : Scheme.{0}} {L : X.Line} (m : HeightMetric L)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) :
    Function.HasFiniteSupport (m.price x)
  one {X : Scheme.{0}} : IsWeil (1 : X.Line) (fun _ => 0)
  iso {X : Scheme.{0}} {L M : X.Line} {h : X → ℝ} (hh : IsWeil L h)
    (e : L.Isomorphic M) : IsWeil M h
  mul {X : Scheme.{0}} {L M : X.Line} {h g : X → ℝ} (hh : IsWeil L h) (hg : IsWeil M g) :
    IsWeil (L * M) (fun x => h x + g x)
  div {X : Scheme.{0}} {L M : X.Line} {h g : X → ℝ} (hh : IsWeil L h) (hg : IsWeil M g) :
    IsWeil (L / M) (fun x => h x - g x)
  pow {X : Scheme.{0}} {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (n : ℕ) :
    IsWeil (L ^ n) (fun x => n * h x)
  pull {X Y : Scheme.{0}} {L : Y.Line} {h : Y → ℝ} (hh : IsWeil L h) (f : X ⟶ Y) :
    IsWeil (f.lineMap L) (fun x => h (f x))
  exists_height {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp K) [IsProper π] (L : X.Line) : ∃ h, IsWeil L h
  lower {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h)
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      IsUnit (s x.support) → C ≤ h x.support
  lower_big {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z → C ≤ h x.support
  eval_big {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : Big L)
    {s : X.Raw} (hs : X.RegAt (genericPoint X) s) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∉ Z → height (x.eval s) ≤ n * h x.support + C
  northcott {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : L.IsAmple)
    {F : Type} [Field F] [NumberField F] (C : ℝ) :
    {x : X.pt F | h x.support ≤ C}.Finite

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper bound for adelic height by discriminant plus truncated counting

Given equipped frame atlas, specializing along a generic sequence of
points, with the number field arithmetic Jacobian theorem (`BoundedDegreeJacobianBound`).
-/

section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge


variable {k : Type} [Field k] [NumberField k]
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} {D : Set X} {L : X.Line}
  {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} {u : Ultrafilter I}
  {v : ∀ i, Place (F i)} {c : X}

section
variable [CharZero X.Fn] (T : Atlas L D)

def jacobian (a : T.A) : X.Fn := T.b.det (fun j => dlog ℚ (T.f a j))

end

open Function

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_ConjugateSequences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing up the conjugate sequences

`Witness` specifies an enlargement E of the function field K,
inside an ultraproduct of number fields N, with marker `t`.
A finite group acts; on its invariant field, evaluation lands
in the ultraproduct of rational fields.
-/

section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

namespace Witness
attribute [instance] fieldN nfN group fin fieldE charE fgE act fieldL charL alg finite

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Ultrafield_BoundedHeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

def cheap (H : ι → ℝ) (x : Ultrafield u F) : Prop :=
  ∃ C, ∀ᶠ i in u, height (x.rep i) ≤ C * H i

variable {H : ι → ℝ}

lemma cheap_mk (a : ∀ i, F i) :
    cheap H (mk (u := u) a) ↔ ∃ C, ∀ᶠ i in u, height (a i) ≤ C * H i :=
  exists_congr fun _ => eventually_congr ((eventually_rep_mk u a).mono fun _ h => by rw [h])

variable [∀ i, Algebra.IsAlgebraic ℚ (F i)]

section

/-- Subfield of sequences of height big-O of the given scale. -/
def bddHeight (h : Tendsto H u atTop) : Subfield (Ultrafield u F) where
  carrier := {x | cheap H x}
  zero_mem' := by
    rw [← map_zero mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  one_mem' := by
    rw [← map_one mk]
    exact (cheap_mk _).mpr ⟨0, .of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← map_neg]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.neg_apply, height_neg]⟩
  inv_mem' := by
    rintro a ⟨C, ha⟩
    rw [← mk_rep a, ← mk_inv]
    exact (cheap_mk _).mpr ⟨C, by simpa only [Pi.inv_apply, height_inv]⟩
  mul_mem' := by
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_mul]
    refine (cheap_mk _).mpr ⟨C + D, ?_⟩
    filter_upwards [ha, hb] with i hai hbi
    rw [add_mul]
    exact (height_mul_le ..).trans (add_le_add hai hbi)
  add_mem' := by
    rintro a b ⟨C, ha⟩ ⟨D, hb⟩
    rw [← mk_rep a, ← mk_rep b, ← map_add]
    refine (cheap_mk _).mpr ⟨1 + (C + D), ?_⟩
    filter_upwards [ha, hb, h.eventually (eventually_ge_atTop (Real.log 2))] with i hai hbi hi
    rw [add_mul, one_mul, add_mul]
    exact (height_add_le ..).trans (add_le_add hi (add_le_add hai hbi))

end

end OAI.NumberTheory.Vojta.Geometry.Ultrafield
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_WitnessExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the witness

Build the fields E and L and marker for a finite family of functions
at a given evaluation. See `exists_witness` at the end of the file.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}

noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Comparison_WeilHeights
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Scheme.{0}} {π : X ⟶ Sp K}

/-- Absolute logarithmic projective coordinate height formula. -/
def proHeight [IsProper π] {ι : Type} (s : ι → X.Raw) (x : AlgPoint π (AlgebraicClosure K)) : ℝ :=
  Height.logHeight (fun i => x.desc.eval (s i)) / Module.finrank ℚ x.field

local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)

structure WeilFacts (π : X ⟶ Sp K) [IsProper π] : Prop where
  exists_height (L : X.Line) : ∃ h : Funcs π, IsWeilHeight L h
  iff {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (k : Funcs π) :
    IsWeilHeight L k ↔ ∃ C : ℝ, ∀ x, |k x - h x| ≤ C
  pull {Y : Scheme.{0}} [IsIntegral Y]
      (f : Y ⟶ X) [IsProper (f ≫ π)]
      {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) :
    IsWeilHeight (f.lineMap L) (fun y => h (AlgPoint.image f y))
  tensor {L M : X.Line} {h k : Funcs π}
      (hh : IsWeilHeight L h) (hk : IsWeilHeight M k) :
    IsWeilHeight (L * M) (fun x => h x + k x)
  iso {L M : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (e : L.Isomorphic M) :
    IsWeilHeight M h
  generated {M : X.Line} {ι : Type} [Finite ι] (s : ι → X.Raw) (hs : M.Generates s) :
    IsWeilHeight M (proHeight s : Funcs π)
  criterion {L : X.Line} (h : Funcs π)
      {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsProper (f ≫ π)] [Surjective f]
      {M N : Y.Line} (e : (f.lineMap L).Isomorphic (M / N))
      {ι κ : Type} [Finite ι] [Finite κ]
      {s : ι → Y.Raw} {t : κ → Y.Raw} (hs : M.Generates s) (ht : N.Generates t) :
    IsWeilHeight L h ↔ ∃ C : ℝ, ∀ y,
      |h (AlgPoint.image f y) - (proHeight s y - proHeight t y)| ≤ C
  presentation (L : X.Line) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (f : Y ⟶ X),
      IsProjective (f ≫ π) ∧ Surjective f ∧
        ∃ (M N : Y.Line), (f.lineMap L).Isomorphic (M / N) ∧
          (∃ (ι : Type) (_ : Finite ι) (s : ι → Y.Raw), M.Generates s) ∧
          (∃ (κ : Type) (_ : Finite κ) (t : κ → Y.Raw), N.Generates t)

def WeilTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π], WeilFacts π

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_Model
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of proper models

For `X` proper integral over a number field `K`, spread it out as a
separated scheme of finite type over the ring of integers. Embed that
in a proper scheme by Nagata compactification; then take the schematic
closure of `X`. This gives an integral proper model.

Base change then supplies counting models over rings of S-integers.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

namespace Model

open OAI.NumberTheory.Transcendence.Spread

/-- Spread the underlying separated scheme. -/
lemma spread (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp (𝓞 K)), IsSFT p ∧
      ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K)) := by
  let T := (RingTower.factorial (𝓞 K) K).spec
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP (show X ⟶ T.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i, hi, h⟩ := (Tower.descendsWith_of_spreads (X := T) @IsSeparated (f := π)
    (inferInstance : IsSeparated π)).exists_stage
  lift i to ℕ using hi
  let A := Localization.Away (i.factorial : 𝓞 K)
  let φ : A →+* K :=
    IsLocalization.Away.lift _ (RingTower.factorial_unit (𝓞 K) K i)
  obtain ⟨Y, p, j, hp, pb, hsep⟩ :
      ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp A), ∃ j, IsFP p ∧
        IsPullback j π p (Sp.map φ) ∧ IsSeparated p := h
  let u := Sp.map (algebraMap (𝓞 K) A)
  have : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (i.factorial : 𝓞 K)
  refine ⟨Y, p ≫ u, ⟨⟩, j, ?_⟩
  suffices sq : IsPullback (Sp.map φ) (𝟙 _) u (Sp.map (algebraMap (𝓞 K) K)) by
    simpa only [Category.comp_id] using pb.paste_vert sq
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, ← Sp.map_comp]
  congr 1
  exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ (RingTower.factorial_unit (𝓞 K) K i) _

end Model

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_Metric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal properties of Weil heights

Including finite support of local formulas, group operations and pullback;
local estimates for any regular section along ultrafilters with center.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

namespace HeightMetric

variable {F : Type} [Field F] [NumberField F]

lemma center_const (x : X.pt F) (u : Ultrafilter (Place F))
    (hu : (u : Filter (Place F)) ≤ cofinite) :
    IsCenter u (fun _ => x) (fun v => v) x.support where
  support := tendsto_const_nhds
  upper {s} _ := ⟨0, ((Place.eventually_le_one (x.eval s)).filter_mono hu).mono
    fun _ hi => by simpa using hi⟩
  unit_iff {s} _ := by
    rw [← isUnit_map_iff x.evalOs, ← Scheme.pt.eval_def, isUnit_iff_ne_zero]
    constructor
    · intro h
      exact ⟨0, ((Place.eventually_one h).filter_mono hu).mono fun _ hi => by simp [hi]⟩
    · rintro ⟨C, hc⟩
      obtain ⟨v, hv⟩ := hc.exists
      exact v.abv.pos_iff.mp ((Real.exp_pos _).trans_le hv)

lemma finite_price (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport (m.price x) := by
  change ∀ᶠ v in cofinite, m.price x v = 0
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ v in u, m.price x v = 0
  obtain ⟨s, hs⟩ := L.exists_frame' x.support
  obtain ⟨C, hC⟩ := m.frame (center_const x u hu) hs (Pi.isUnit_iff.mp s.isUnit _)
  have ev : ∀ᶠ v : Place F in u, C v.base = 0 :=
    hu (Place.hasFiniteSupport_base C.hasFiniteSupport)
  filter_upwards [hC, ev, (Place.eventually_log (x.eval s)).filter_mono hu] with v hv h1 h2
  simpa [h1, h2] using hv

lemma finite_weighted (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport fun v : Place F => v.weight * m.price x v :=
  (m.finite_price x).mul_right Place.weight

end HeightMetric

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

lemma PlaceBound.weighted_sub_le (C : PlaceBound) {f g : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ v, f v - g v ≤ C v.base) :
    (∑ᶠ v : Place K, v.weight * f v) - (∑ᶠ v : Place K, v.weight * g v) ≤
      ∑ᶠ b, C b := by
  have hf' : Function.HasFiniteSupport (fun v : Place K => v.weight * f v) :=
    hf.mul_right Place.weight
  have hg' : Function.HasFiniteSupport (fun v : Place K => v.weight * g v) :=
    hg.mul_right Place.weight
  rw [← finsum_sub_distrib hf' hg', ← Place.weighted_base K C.hasFiniteSupport]
  refine finsum_le_finsum' (hf'.sub hg')
    ((Place.hasFiniteSupport_base C.hasFiniteSupport).mul_right Place.weight) (fun v => ?_)
  simpa only [Pi.sub_apply, Pi.mul_apply, ← mul_sub] using
    mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_Truncation
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The counting function

Relate contact on models with membership of a center at moving
places. This yields the comparison results, including invariance
up to O(1) under change of model (and of S).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open CategoryTheory AlgebraicGeometry NumberField TopologicalSpace Filter Topology
open OAI.NumberTheory.Transcendence Arith
open scoped Classical

namespace ReductionModel

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
variable {I : Type} {u : Ultrafilter I}

lemma patch [NoetherianSpace X] {d : I → X} {c : X}
    (lim : Spectral.IsLimit (u.map d) c) {s : Set X} (hs : IsOpen s) :
    ∀ᶠ i in u, c ∈ s ↔ d i ∈ s := by
  have e : c ∈ s ↔ ∀ᶠ i in u, d i ∈ s :=
    lim hs (NoetherianSpace.isCompact _)
  by_cases h : c ∈ s
  · exact (e.mp h).mono fun _ hi => iff_of_true h hi
  · have := mt e.mpr h
    exact (Ultrafilter.eventually_not.mpr this).mono fun _ hi => iff_of_false h hi

section Moving
variable {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

lemma eventually_good (M : ReductionModel π) (x : ∀ i, X.pt (F i))
    {v : ∀ i, Place (F i)} (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∃ w, v i = .fin w ∧ w.comap (π.pt (x i)).toRingHom ∉ M.S := by
  let f := fun w : FinPlace K => some w.resPrime
  have h := (M.S.finite_toSet.image f).insert none
  filter_upwards [mv.eventually h.eventually_cofinite_notMem] with i hi
  cases e : v i with
  | inf _ =>
    exact False.elim (hi (by rw [e, Place.base_inf]; exact Set.mem_insert _ _))
  | fin w =>
    refine ⟨w, rfl, fun hw => hi (Set.mem_insert_of_mem _ ⟨_, hw, ?_⟩)⟩
    simp [e, f]

lemma noetherian (M : ReductionModel π) : AlgebraicGeometry.IsNoetherian M.Y := by
  have := countingBase_finiteType M.S
  have := Algebra.FiniteType.isNoetherianRing ℤ (countingBase M.S)
  exact isNoetherian_of_finiteType M.model

end Moving

variable {F : Type} [Field F] [NumberField F]

lemma center_constant (cs : CenterSpec) (u : Ultrafilter I) (x : X.pt F) (v : I → Place F) :
    IsCenter u (fun _ => x) v x.support := by
  obtain ⟨c, hc⟩ := cs.exists_center (𝟙 (Sp F)) u (fun _ => ⟨𝟙 _⟩) v
  have := hc.map x.hom
  have eq : x.hom.pt ⟨𝟙 _⟩ = x := Scheme.pt.ext (Category.id_comp _)
  rwa [eq, show c = IsLocalRing.closedPoint F from Subsingleton.elim _ _] at this

variable {Y : Scheme.{0}} {q : Y ⟶ Sp K}

def cap : Option Nat.Primes → ℝ
 | none => 0
 | some p => Real.log p.val

lemma le_cap (M : ReductionModel π) (D : Set X) (x : X.pt F) (v : Place F) :
    M.localCount D x v ≤ cap v.base := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    have e := le_self_pow₀ w.one_lt_step.le w.e_pos.ne'
    rw [w.step_pow_e] at e
    simp only [localCount, Place.base_fin, cap]
    split
    · exact Real.log_le_log w.step_pos e
    · exact Real.log_nonneg (w.one_lt_step.le.trans e)

lemma count_sub_le {M : ReductionModel π} {N : ReductionModel q}
    {D : Set X} {E : Set Y} {x : X.pt F} {y : Y.pt F}
    (hx : Function.HasFiniteSupport (M.localCount D x))
    (hy : Function.HasFiniteSupport (N.localCount E y))
    {s : Set (Option Nat.Primes)} (hs : s.Finite)
    (h : ∀ v : Place F, v.base ∉ s → M.localCount D x v = N.localCount E y v) :
    M.count D x - N.count E y ≤ ∑ᶠ b, s.indicator cap b := by
  have hs' : (Function.support (s.indicator cap)).Finite :=
    hs.subset fun _ hb => of_not_not fun h => hb (Set.indicator_of_notMem h _)
  rw [count_eq_mean, count_eq_mean]
  refine PlaceBound.weighted_sub_le (Finsupp.ofSupportFinite _ hs') hx hy fun v => ?_
  rw [Finsupp.ofSupportFinite_coe]
  by_cases hv : v.base ∈ s
  · rw [Set.indicator_of_mem hv]
    exact (sub_le_self _ (N.localCount_nonneg E y v)).trans (M.le_cap ..)
  · rw [Set.indicator_of_notMem hv, h v hv, sub_self]

end ReductionModel

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_Archimedean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Continuous archimedean metrics: existence and estimates at centers. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith NumberField

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {L : X.Line}

namespace HermitianMetric

lemma local_metric [CompactSpace (X.pt ℂ)] [T2Space (X.pt ℂ)]
    (L : X.Line) (x : X.pt ℂ) :
    ∃ w : X.pt ℂ → ℝ, Good L w ∧ (∀ y, 0 ≤ w y) ∧ ∀ᶠ y in 𝓝 x, 0 < w y := by
  obtain ⟨t, ht⟩ := (L⁻¹).exists_frame' x.support
  obtain ⟨U, hU, ht⟩ := ht.exists_regOn
  obtain ⟨b, hb, hx, hn⟩ := exists_tsupport_one_of_isOpen_isClosed
    (U.isOpen.preimage Scheme.pt.continuous_support) isClosed_closure.isCompact
    (show IsClosed {x} from isClosed_singleton) (Set.singleton_subset_iff.mpr hU)
  refine ⟨fun y => b y * ‖y.eval t‖, ?_, fun y => mul_nonneg (hn y).1 (norm_nonneg _), ?_⟩
  · intro y s hs
    by_cases hy : y ∈ tsupport b
    · have hr := (ht (hb hy)).mul hs
      rw [inv_mul_cancel] at hr
      simp only [mul_assoc, ← norm_mul, ← map_mul]
      exact b.continuous.continuousAt.mul (Scheme.pt.continuousAt_eval hr.scheme).norm
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · have : 0 < b x := (show b x = 1 from hx rfl).symm ▸ zero_lt_one
    filter_upwards [b.continuous.continuousAt.eventually (lt_mem_nhds this)] with y hy
    exact mul_pos hy (norm_pos_iff.mpr (t.isUnit.map y.eval).ne_zero)

lemma exists_metric (π : X ⟶ Sp K) [IsProper π] (L : X.Line) :
    Nonempty (HermitianMetric L) := by
  have := compact π
  have := sep_of_sep π
  choose w hw hn hp using local_metric L
  obtain ⟨J, _, hJ⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | 0 < w x y}) (fun x _ => hp x)
  let v (y) := ∑ x ∈ J, w x y
  have pos (y) : 0 < v y :=
    Finset.sum_pos' (fun x _ => hn x y) (by simpa using hJ (Set.mem_univ y))
  have good : Good L v := by
    intro y s hs
    simp only [v, Finset.sum_mul]
    exact tendsto_finsetSum J (fun x _ => hw x hs)
  refine ⟨⟨fun y => v y + v y.conj, fun _ => add_pos (pos _) (pos _), fun y => ?_, ?_⟩⟩
  · change _ + v y.conj.conj = _
    rw [Scheme.pt.conj_conj]
    exact add_comm ..
  · intro y s hs _
    simp only [add_mul]
    refine (good hs).add ?_
    have hs' : L.RegAt y.conj.support s := by simpa
    simpa [Function.comp_def] using (good hs').comp Scheme.pt.continuous_conj.continuousAt

end HermitianMetric

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_Center
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Centers

Take an ultraproduct of number-field points, and the valuation ring
of elements bounded at the given sequence of places (in the adelic
sense: the bound must be 1 if the underlying rational place escapes).
Reducing a point across this valuation ring characterizes centers
and proves existence, uniqueness and a specialization criterion.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (v : ∀ i, Place (F i))

variable {u v}

namespace IsUltrapoint

variable {x : ∀ i, X.pt (F i)} {a : X.pt (Ultrafield u F)}

lemma isCenter_of_extension (ha : IsUltrapoint u x a)
    {y : X.pt (centerRing u v)} (hy : y.map (centerRing u v).subtype = a) :
    IsCenter u x v y.support := by
  have sp : a.support ⤳ y.support := by
    rw [← hy]
    exact y.specializes_support_map _
  have eq {s : X.Raw} (hs : X.RegAt y.support s) :
      (y.eval s).val = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s :=
      (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← hy, Scheme.pt.eval_map_of_reg _ _ _ hs]
    rfl
  refine ⟨ha.support.mono_right sp, fun hs => ?_, fun hs => ?_⟩
  · rw [← mk_mem_centerRing, ← eq hs]
    exact Subtype.property _
  · rw [← isUnit_centerRing (eq hs), Scheme.pt.eval_def, isUnit_map_iff]

lemma extension_aux (ha : IsUltrapoint u x a)
    {d : X} (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : X.Raw} (_ : X.RegAt d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧
      y.support ⤳ d ∧ (IsCenter u x v d → y.support = d) := by
  have sp := ha.specializes hd
  let f := a.evalOs.comp (X.generizationOs sp)
  have fac : (X.ptOs d).map f = a := by
    rw [← Scheme.pt.map_map, Scheme.ptOs_map_generizationOs, Scheme.pt.ptOs_map_evalOs]
  have eq {s : X.Raw} (hs : X.RegAt d s) :
      f (s d) = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s := (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← fac, Scheme.pt.eval_map_of_reg, Scheme.pt.eval_ptOs]
    rwa [Scheme.pt.support_ptOs]
  let g := f.codRestrict (centerRing u v) (by
    intro b
    obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
    rw [eq hs, mk_mem_centerRing]
    exact hb hs)
  refine ⟨(X.ptOs d).map g, ?_, ?_, fun h => ?_⟩
  · rw [Scheme.pt.map_map]
    exact fac
  · simpa using (X.ptOs d).specializes_support_map g
  · have : IsLocalHom g := by
      constructor
      intro b hb
      obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
      exact (h.unit_iff hs).mpr ((isUnit_centerRing (b := g _) (eq hs)).mp hb)
    rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]

lemma isCenter_iff (ha : IsUltrapoint u x a) (c : X) :
    IsCenter u x v c ↔
      ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧ y.support = c := by
  constructor
  · intro h
    obtain ⟨y, hy, _, e⟩ := ha.extension_aux h.support h.upper
    exact ⟨y, hy, e h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ha.isCenter_of_extension hy

end IsUltrapoint

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_Formula
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The model formula computes Weil heights

* Finite-place valuations in a line model, independent of frame;
  the corresponding prices commute with field extension and
  satisfy the local height estimate.
* Thus model and Hermitian data give a height metric. Rewrite to
  the classical formula, show descent to closed points, and the
  characterization up to bounded error.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith

section

namespace OAI.NumberTheory.Vojta.Geometry.LineModel

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Line}
  (m : LineModel π L)
  {F : Type} [Field F] [NumberField F]

lemma ord_spec (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) :
    m.HasOrder x w a (m.ord x w a) := by
  apply Classical.epsilon_spec
  have hs := m.frame_reg x w
  have hs' := Pi.isUnit_iff.mp (m.frame x w).isUnit (m.extPt x w).support
  have hn := m.frame_ne x w hs hs'
  let b := a / (x.eval m.iso * (m.j.pt x).eval (m.frame x w))
  refine ⟨-WithZero.log (w.valuation F b), m.extPt x w, m.extPt_map x w, _, hs, hs', ?_⟩
  rw [neg_neg, ← FinPlace.abv_eq_step_zpow_iff]
  exact w.abv_eq_step (div_ne_zero ha hn)


/-! ### Combined metric and formula -/

end OAI.NumberTheory.Vojta.Geometry.LineModel
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor certificate

We prove `tensorPrinciple` using separation and the Levi invariant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-! ## Polynomial extension of invariance -/

/-! ## Upper triangular change of basis -/

variable [DecidableEq ι] {a : Word n m → ℤ}

variable {c : Cell n → ℕ}

structure GoodContract (x : Tup n → K) where
  m : ℕ
  positive : 0 < m
  a : Word n m → ℤ
  c : Cell n → ℕ
  counts_eq : WithCounts a c
  increasing : Increasing c
  total : ∀ i, ∑ j, slot c i j = m
  ne : contract a x ≠ 0
  equivariant : ∀ g : GLs n K, Tri g →
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i

/-! ## Valuative estimates -/

lemma contract_mem (a : Word n m → ℤ) (O : ValuationSubring K)
    (x : Tup n → K) (r : K) (h : ∀ j, r * x j ∈ O) :
    r ^ m * contract a x ∈ O := by
  rw [contract, ← smul_eq_mul, ← smul_dotProduct, ← monos_smul, dotProduct]
  simp only [monos_apply, Pi.smul_apply, smul_eq_mul, ivec]
  exact sum_mem fun z _ => mul_mem (prod_mem fun _ _ => h _) (intCast_mem O _)

lemma GoodContract.bound {x : Tup n → K} (b : GoodContract x)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (y : Tup n → K) (d : Cell n → ℝ) (r : ℝ)
    (h : ∀ j, v (y j) ≤ r * wtProd d j) :
    v (contract b.a y) ≤ r ^ b.m * ∏ i, d i ^ b.c i := by
  let s := Finset.univ.filter fun z => b.a z ≠ 0
  have eq (y : Tup n → K) : ∑ z ∈ s, monos b.m y z * ivec K b.a z = contract b.a y :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro z _ hn; simp [s] at hn; simp [ivec, hn])
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    b.ne (by rw [← eq, he, Finset.sum_empty])
  obtain ⟨z, hz, hle⟩ := hv.finset_image_add_of_nonempty
    (fun z => monos b.m y z * ivec K b.a z) hs
  rw [← eq]
  refine hle.trans ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _)
    (hv.apply_intCast_le_one)).trans ?_

  rw [monos_apply, map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, b.counts_eq z (Finset.mem_filter.mp hz).2]

/-! ## Conclusion -/

variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma GoodContract.change (b : GoodContract (coords e t))
    (f : ∀ i, Basis (Fin (n i)) K (E i)) (hf : ∀ i, Upper (e i) (f i)) :
    contract b.a (coords e t) *
      (∏ i, ∏ j, ((e i).repr (f i j) j) ^ slot b.c i j) =
      contract b.a (coords f t) := by
  rw [← act_coords e t f, b.equivariant _ (fun i => mem_par.mpr fun _ _ h => hf i _ _ h),
    Fintype.prod_sigma]
  rfl

def GoodContract.cert (b : GoodContract (coords e t)) : Certificate n t where
  basis := e
  w := slot b.c
  m := b.m
  m_pos := b.positive
  w_mono := b.increasing
  w_sum := b.total
  q := contract b.a (coords e t)
  q_ne := b.ne
  mem O f hf r h := by
    rw [mul_assoc, b.change e f hf]
    exact contract_mem _ _ _ _ h
  le v hv f hf d r h := by
    have eq := congrArg v (b.change e f hf)
    rw [map_mul] at eq
    simp only [map_prod, map_pow] at eq
    rw [eq]
    have := b.bound v hv (coords f t) (fun a => d a.1 a.2) r h
    rw [Fintype.prod_sigma] at this
    exact this

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LineBundle_RationalFunctions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

/-- Field of ratios of sections of powers (including the 0th power). -/
def ratioField (L : X.Line) : Subfield X.Fn where
  carrier := {f | ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
    X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s}
  zero_mem' := ⟨0, 1, 0, by rw [pow_zero]; exact reg_one _, reg_zero _, by simp⟩
  one_mem' := ⟨0, 1, 1, by rw [pow_zero]; exact ⟨reg_one _, reg_one _, by simp⟩⟩
  neg_mem' := by
    rintro f ⟨n, s, t, hs, ht, hx, he⟩
    exact ⟨n, s, -t, hs, ht.neg, hx, by rw [map_neg, he, neg_mul]⟩
  add_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*u+s*v, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, (ht.mul hu).add (hs.mul hv), mul_ne_zero hx hx', by
      rw [add_mul, mul_assoc, mul_left_comm _ g]⟩
  mul_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*v, ?_⟩
    rw [pow_add, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, ht.mul hv, mul_ne_zero hx hx', mul_mul_mul_comm ..⟩
  inv_mem' := by
    intro f h
    by_cases hf : f = 0
    · subst f; rwa [inv_zero]
    obtain ⟨n, s, t, hs, ht, hx, he⟩ := h
    exact ⟨n, t, s, ht, hs, he.symm ▸ mul_ne_zero hf hx, by rw [he, inv_mul_cancel_left₀ hf]⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LineBundle_Volume
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Volume criterion for bigness

To further pin down the hypothesis "big" in Theorem A (even on
non-projective proper varieties), here is the bridge with maximal
growth of the dimension of global sections. We work on any proper
integral variety in characteristic zero.

We formulate the numerical condition without real limits: `h⁰(mL)` is
frequently bounded below by a positive constant times `m^dim`. We
also prove that then this lower bound holds eventually (changing
constant). See `big_iff_volume`, `volume_of_big`.

Proof sketch. For big L, lower-bound using a transcendence basis and
expressing it by ratios of sections. For non-big L (say L effective),
there is a rational function f transcendental over all ratios.
Spanning global sections of mL times `1,f,...,f^m` inside the function
field thus gives a space of dimension `(m+1) h⁰(mL)`. But this space
still grows at most like `m^dim`, by a box estimate using properness to
control denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Volume

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) (L : X.Line)

@[expose] def sections :
    letI := π.spFn.toAlgebra; Submodule K X.Fn :=
  letI := π.spFn.toAlgebra
  { carrier := {a | ∃ s : X.Raw, L.Reg s ∧ X.atGen s = a}
    zero_mem' := ⟨_, reg_zero _, map_zero _⟩
    add_mem' := by
      rintro _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩
      exact ⟨_, hs.add ht, map_add ..⟩
    smul_mem' := by
      rintro c _ ⟨s, hs, rfl⟩
      refine ⟨_, fun x => (hs x).left_mul (X.regAt_𝒪.mpr (π.regAt_spCoord c x)), ?_⟩
      rw [Algebra.smul_def, map_mul]; rfl }

@[expose] def h0 : ℕ :=
  letI := π.spFn.toAlgebra; finrank K (sections π L)

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_LocalGenerator
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local generators of the log canonical bundle
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open KaehlerDifferential

/-- Dlog determinant gives a local generator, under a fixed choice of identification
of the generic line with the top exterior power of Kähler differentials. -/
def ChartGeneratorThm : Prop :=
  ∀ {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} {D : Set X}, SNC π D →
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.Os x), IsLogChart π D x z →
      ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
        X.atGen u.val = c * b.det (fun i =>
          (X.toFn x (z i))⁻¹ • KaehlerDifferential.D k X.Fn (X.toFn x (z i)))

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduced structure on SNC boundaries

Over a reduced base, the reduced structure on a relative SNC boundary
has ideal the product of the label ideals. In particular it's Cartier,
and the formula persists on pullback as long as the pullback is SNC with
the same labels, again over a reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

lemma le_prod_labels (hs : f.SNC I) {J : X.IdealSheafData} (s : Finset ι) :
    J ≤ ∏ i ∈ s, I i ↔ ∀ i ∈ s, J ≤ I i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : X.IdealSheafData) = ⊤ from rfl]
    simp
  | @insert j s hj ih =>
    have m := mul_eq_inf (isCartier_prod (s := s) fun i _ => hs.isCartier i) (J := I j)
      (by
        rw [comap_prod]
        refine isCartier_prod fun i hi => ?_
        exact (hs.stratum_one j (ker_subschemeι _)).isCartier
          ⟨i, fun h => hj (h ▸ hi)⟩)
    rw [Finset.prod_insert hj, mul_comm, m, le_inf_iff, ih, and_comm]
    simp

lemma boundaryIdeal_eq_prod [Fintype ι] [IsReduced S] (hs : f.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) :
    boundaryIdeal D = ∏ i, I i := by
  apply le_antisymm
  · rw [le_prod_labels hs]
    intro i _
    have := (hs.stratum_one i (ker_subschemeι _)).smooth
    have := Smooth.isReduced ((I i).subschemeι ≫ f)
    rw [le_iff_support]
    change ((I i).support : Set X) ⊆ _
    rw [coe_support_boundaryIdeal]
    exact fun x hx => subset_closure ((hD x).mpr ⟨i, hx⟩)
  · rw [le_boundaryIdeal_iff]
    intro x hx
    obtain ⟨i, hi⟩ := (hD x).mp hx
    exact mem_support_prod.mpr ⟨i, Finset.mem_univ _, hi⟩

lemma SNC.isCartier [IsReduced S] (h : SNC f D) : (boundaryIdeal D).IsCartier := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  let := Fintype.ofFinite ι
  rw [boundaryIdeal_eq_prod hs hD]
  exact isCartier_prod fun i _ => hs.isCartier i

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

open CategoryTheory.Limits TopologicalSpace

open IsLocalRing

open Filter Topology

namespace NC

variable [IsReduced S]

lemma isCartier (h : NC f D) : (boundaryIdeal D).IsCartier := by
  refine isCartier_of_etaleLocal fun x => ?_
  obtain ⟨Y, p, _, hx, hs⟩ := h x
  refine ⟨Y, p, inferInstance, hx, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.isCartier

end NC

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma reindex {κ : Type} [Fintype κ] (h : IsLogChart f D x z) (e : κ ≃ ι) :
    IsLogChart f D x (z ∘ e) :=
  ⟨h.chart.reindex e, (e.prod_comp z).symm ▸ h.eqn⟩

lemma isUnit_off (h : IsLogChart f D x z) (hD : IsClosed D) (hx : x ∉ D) (i : ι) :
    IsUnit (z i) := by
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top] at hx
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hx

open Filter Topology

lemma eventually (w : ι → X.Raw) (h : IsLogChart f D x fun i => w i x)
    (hw : ∀ i, X.RegAt x (w i)) (hc : (boundaryIdeal D).IsCartier) :
    ∀ᶠ y in 𝓝 x, IsLogChart f D y fun i => w i y := by
  have hr : X.RegAt x (∏ i, w i) := (X.regAtSubring x).prod_mem fun i _ => hw i
  filter_upwards [h.chart.eventually w hw,
    (hc.fg.fgAt x).eventually_eq (fgAt_span_singleton hr)
      (by rw [Finset.prod_apply]; exact h.eqn)] with y hy he
  exact ⟨hy, by rw [he, Finset.prod_apply]⟩

end IsLogChart

open KaehlerDifferential

omit [Fintype ι] in
lemma exists_chart_unit {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {φ : R →+* A} {κ : Type} {z : ι → A} {t : κ → A}
    (h : φ.FormalChart (Sum.elim z t)) :
    ∃ t' : κ → A, φ.FormalChart (Sum.elim z t') ∧ ∀ j, IsUnit (t' j) := by
  classical
  let := φ.toAlgebra
  have h' : (algebraMap R A).FormalChart (Sum.elim z t) := h
  have : ∀ j, ∃ a, IsUnit a ∧ KaehlerDifferential.D R A (t j) = KaehlerDifferential.D R A a := by
    intro j
    by_cases hu : IsUnit (t j)
    · exact ⟨_, hu, rfl⟩
    · have hv := IsLocalRing.isUnit_or_isUnit_of_add_one
        (show (t j + 1) + -(t j) = 1 by simp)
      exact ⟨_, hv.resolve_right (fun h' => hu (by simpa using h'.neg)), by simp⟩
  choose t' ht' hd using this
  refine ⟨t', RingHom.FormalChart.of_basis h'.formallySmooth h'.basis ?_, ht'⟩
  intro i
  rw [h'.basis_apply]
  cases i
  · rfl
  · exact hd _

open Scheme.Hom

lemma extends_logChart {z : ι → X.Os x} (h : f.Coord x z)
    (he : (boundaryIdeal D).stalk x = Ideal.span {∏ i, z i}) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → X.Os x), IsLogChart f D x (Sum.elim z t) := by
  obtain ⟨t0, h0⟩ := h.exists_chart
  obtain ⟨t, ht, hu⟩ := exists_chart_unit h0.formal
  have : IsUnit (∏ j, t j) :=
    Finset.prod_induction t IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)
  refine ⟨_, inferInstance, t, ⟨h0.fpAt, ht⟩, ?_⟩
  rw [Fintype.prod_sum_type]
  exact he.trans (Ideal.span_singleton_mul_right_unit this _).symm

lemma SNC.exists_logChart [IsReduced S] {n : ℕ} (h : SNC f D) (x : X) (hn : f.rdim x = n) :
    ∃ z : Fin n → X.Os x, IsLogChart f D x z := by
  classical
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  let := Fintype.ofFinite ι
  obtain ⟨z, hz, e⟩ := hs.coord x
  obtain ⟨κ, _, t, ht⟩ := extends_logChart (D := D) hz (by
    rw [boundaryIdeal_eq_prod hs hD]
    exact stalk_prod_active I e)
  exact ⟨_, ht.reindex (_root_.Finite.equivFinOfCardEq (ht.chart.rdim.symm.trans hn)).symm⟩

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_AffineChart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings in terms of maps to affine space

* Crossing charts (in terms of coordinates) give SNC.
* SNC gives crossing charts Zariski locally.
* NC iff crossing charts étale locally.
* Product equation for the boundary in crossing charts.

Here we mostly work over any reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X} {ι : Type}

open Scheme.IdealSheafData AffineSpace

open Filter Topology

section Charts

variable [Fintype ι] {x : X} {z : ι → X.Os x}

lemma IsLogChart.mem_iff (h : IsLogChart f D x z) (hD : IsClosed D) :
    x ∈ D ↔ ∃ i, ¬ IsUnit (z i) := by
  rw [← not_iff_not]
  push Not
  refine ⟨fun hx => h.isUnit_off hD hx, fun hu => ?_⟩
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)

lemma exists_crossingChart_on (hD : IsClosed D) (U : X.Opens) (w : ι → X.Raw)
    (hw : ∀ i, X.RegOn U (w i))
    (h : ∀ y ∈ U, IsLogChart f D y (fun i => w i y)) :
    ∃ a, CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) = U.ι.rawMap (w i) := by
  obtain ⟨a, ha, he, hm⟩ := Scheme.Hom.exists_affineSpace_on_of_chart U w hw
    (fun y hy => (h y hy).chart)
  refine ⟨a, ⟨inferInstance, ha, he, ?_⟩, hm⟩
  intro x
  rw [Set.mem_preimage, (h (U.ι x) x.prop).mem_iff hD]
  apply exists_congr
  intro i
  simp only [Set.mem_univ, true_and]
  rw [coord_open_iff, ← isUnit_map_iff (a.mapOs x),
    ← a.rawMap_apply, hm, U.ι.rawMap_apply, isUnit_map_iff]

lemma IsLogChart.exists_affine_open_raw (w : ι → X.Raw)
    (h : IsLogChart f D x (fun i => w i x)) (hw : ∀ i, X.RegAt x (w i))
    (hc : (boundaryIdeal D).IsCartier) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ (U : Set X) ⊆ s ∧
      (∀ i, X.RegOn U (w i)) ∧
      ∀ y ∈ U, IsLogChart f D y (fun i => w i y) := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp
    (((h.eventually w hw hc).and (eventually_all.mpr (fun i => (hw i).eventually))).and
     (eventually_mem_set.mpr hs))
  obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hVo⟩) hx
  exact ⟨U, hU, hxU, fun _ hy => (hV (e hy)).2,
    fun i _ hy => (hV (e hy)).1.2 i,
    fun _ hy => (hV (e hy)).1.1⟩

lemma IsLogChart.exists_crossingChart (h : IsLogChart f D x z) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(ι; S)),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) ⟨x, hx⟩ = (U.ι.mapOs ⟨x, hx⟩) (z i) := by
  choose w hw e using fun i => X.exists_regAt (z i)
  rw [← funext e] at h ⊢
  obtain ⟨U, _, hx, _, hw, hU⟩ := h.exists_affine_open_raw w hw hc univ_mem
  obtain ⟨a, ha, hm⟩ := exists_crossingChart_on hD U w hw hU
  exact ⟨U, hx, a, ha, fun i => congrFun (hm i) _⟩

end Charts

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

structure CanonicalSpec : Prop where
  canonical_baseChange {X Y S T : Scheme.{0}} {p : Y ⟶ X} {q : T ⟶ S}
      {f : X ⟶ S} {g : Y ⟶ T} [Smooth f] :
    IsPullback p g f q → ConstRdim f →
      (canonical g).Isomorphic (p.lineMap (canonical f))
  canonical_precomp {X Y S : Scheme.{0}} (p : Y ⟶ X) [Etale p]
      {f : X ⟶ S} [Smooth f] :
    ConstRdim f →
      (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f))
  canonical_comp {X S T : Scheme.{0}} {f : X ⟶ S} {g : S ⟶ T}
      [Smooth f] [Smooth g] :
    ConstRdim f → ConstRdim g →
      (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g))
  canonical_etale {X S : Scheme.{0}} (f : X ⟶ S) [Etale f] :
    (canonical f).Isomorphic 1
  /-- Comparison section invertible wherever p is étale. -/
  discrepancy {k : Type} [Field k] {X Y : Scheme.{0}} (p : Y ⟶ X)
      {f : X ⟶ Sp k} [Smooth f] {D : Set X} :
    NC f D → SNC (p ≫ f) (p ⁻¹' D) →
    ConstRdim f → ConstRdim (p ≫ f) →
    ∃ s : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg s ∧
      ∀ y, p.EtaleAt y → IsUnit (s y)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

instance instSystemSpot : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True

lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch

/-- Quotient seminorm along a surjective linear map. -/
def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id

end UltrametricSeminorm

/-- Quotient metric induced along a surjective linear map. -/
def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

variable {n : ℕ} (b : Basis (Fin n) K E)

variable (m : AdelicMetric G E)

def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)

def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)

end Flag

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A quotient with small coefficients

We want integer polynomials `P` and `Q` with `Q/P` having Taylor coefficients
matching a given integral constant up to the desired order. The packing argument
allows a bigger box for the coefficients of `Q` than for `P`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : Type*} [Field L] [NumberField L]

/-! ## Collision lemma -/

variable {R S : ℝ}

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-! ## Boxes -/

/-! ## Quotient -/

variable [Finite ι]

@[reducible] noncomputable def _root_.ec43541_9919_1_52 :
    Nat :=
  ec43541_9919_1_38 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_94 :
    Nat :=
  ec43541_9919_1_43 ec43541_9919_1_11

@[reducible] noncomputable def _root_.ec43541_9919_1_167 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_137

@[reducible] noncomputable def _root_.ec43541_9919_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_147

@[reducible] noncomputable def _root_.ec43541_9919_1_169 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_135

@[reducible] noncomputable def _root_.ec43541_9919_1_170 :
    Nat :=
  ec43541_9919_1_76 ec43541_9919_1_32

@[reducible] noncomputable def _root_.ec43541_9919_1_171 :
    Nat :=
  ec43541_9919_1_77 ec43541_9919_1_30

@[reducible] noncomputable def _root_.ec43541_9919_1_172 :
    Nat :=
  ec43541_9919_1_7 ec43541_9919_1_132

@[reducible] noncomputable def _root_.ec43541_9919_1_173 :
    Nat → Nat :=
  Nat.add ec43541_9919_1_167

@[reducible] noncomputable def _root_.ec43541_9919_1_174 :
    Nat :=
  ec43541_9919_1_6 ec43541_9919_1_136

@[reducible] noncomputable def _root_.ec43541_9919_1_175 :
    Nat :=
  ec43541_9919_1_8 ec43541_9919_1_145

@[reducible] noncomputable def _root_.ec43541_9919_1_176 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_157

@[reducible] noncomputable def _root_.ec43541_9919_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_168

@[reducible] noncomputable def _root_.ec43541_9919_1_178 :
    Nat :=
  Nat.add ec43541_9919_1_166 (nat_lit 0)

@[reducible] noncomputable def _root_.ec43541_9919_1_179 :
    Nat :=
  ec43541_9919_1_121 ec43541_9919_1_31

@[reducible] noncomputable def _root_.ec43541_9919_1_180 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_162

@[reducible] noncomputable def _root_.ec43541_9919_1_181 :
    Nat :=
  ec43541_9919_1_122 ec43541_9919_1_25

@[reducible] noncomputable def _root_.ec43541_9919_1_182 :
    Nat :=
  ec43541_9919_1_126 ec43541_9919_1_31

@[reducible] noncomputable def _root_.ec43541_9919_1_183 :
    Nat → Nat :=
  Nat.add ec43541_9919_1_176

@[reducible] noncomputable def _root_.ec43541_9919_1_184 :
    Nat :=
  ec43541_9919_1_122 ec43541_9919_1_58

@[reducible] noncomputable def _root_.ec43541_9919_1_185 :
    Nat :=
  ec43541_9919_1_124 ec43541_9919_1_58

@[reducible] noncomputable def _root_.ec43541_9919_1_186 :
    Nat :=
  ec43541_9919_1_126 ec43541_9919_1_55

@[reducible] noncomputable def _root_.ec43541_9919_1_187 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_182

@[reducible] noncomputable def _root_.ec43541_9919_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_177

@[reducible] noncomputable def _root_.ec43541_9919_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_188

@[reducible] noncomputable def _root_.ec43541_9919_1_191 :
    Nat :=
  Nat.add ec43541_9919_1_127 ec43541_9919_1_65

@[reducible] noncomputable def _root_.ec43541_9919_1_194 :
    Nat :=
  Nat.add ec43541_9919_1_118 ec43541_9919_1_120

@[reducible] noncomputable def _root_.ec43541_9919_1_195 :
    Nat :=
  Nat.add ec43541_9919_1_105 ec43541_9919_1_102

@[reducible] noncomputable def _root_.ec43541_9919_1_196 :
    Nat :=
  Nat.add ec43541_9919_1_112 ec43541_9919_1_103

@[reducible] noncomputable def _root_.ec43541_9919_1_197 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_184

@[reducible] noncomputable def _root_.ec43541_9919_1_198 :
    Nat :=
  Nat.add ec43541_9919_1_142 ec43541_9919_1_52

@[reducible] noncomputable def _root_.ec43541_9919_1_204 :
    Nat :=
  Nat.add ec43541_9919_1_110 ec43541_9919_1_143

@[reducible] noncomputable def _root_.ec43541_9919_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_190

@[reducible] noncomputable def _root_.ec43541_9919_1_206 :
    Nat :=
  Nat.add ec43541_9919_1_164 ec43541_9919_1_110

@[reducible] noncomputable def _root_.ec43541_9919_1_207 :
    Nat :=
  Nat.add ec43541_9919_1_146 ec43541_9919_1_134

@[reducible] noncomputable def _root_.ec43541_9919_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_205

@[reducible] noncomputable def _root_.ec43541_9919_1_213 :
    Nat :=
  Nat.add ec43541_9919_1_170 ec43541_9919_1_140

@[reducible] noncomputable def _root_.ec43541_9919_1_214 :
    Nat :=
  Nat.add ec43541_9919_1_151 ec43541_9919_1_171

@[reducible] noncomputable def _root_.ec43541_9919_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_210

@[reducible] noncomputable def _root_.ec43541_9919_1_216 :
    Nat :=
  Nat.add ec43541_9919_1_140 ec43541_9919_1_158

@[reducible] noncomputable def _root_.ec43541_9919_1_218 :
    Nat :=
  Nat.add ec43541_9919_1_143 ec43541_9919_1_164

@[reducible] noncomputable def _root_.ec43541_9919_1_222 :
    Nat :=
  Nat.add ec43541_9919_1_180 ec43541_9919_1_117

@[reducible] noncomputable def _root_.ec43541_9919_1_223 :
    Nat :=
  Nat.add ec43541_9919_1_163 ec43541_9919_1_149

@[reducible] noncomputable def _root_.ec43541_9919_1_224 :
    Nat :=
  Nat.add ec43541_9919_1_169 ec43541_9919_1_160

@[reducible] noncomputable def _root_.ec43541_9919_1_225 :
    Nat :=
  Nat.add ec43541_9919_1_179 ec43541_9919_1_128

@[reducible] noncomputable def _root_.ec43541_9919_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_215

@[reducible] noncomputable def _root_.ec43541_9919_1_227 :
    Nat :=
  ec43541_9919_1_7 ec43541_9919_1_214

@[reducible] noncomputable def _root_.ec43541_9919_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_226

@[reducible] noncomputable def _root_.ec43541_9919_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_226

@[reducible] noncomputable def _root_.ec43541_9919_1_231 :
    Nat :=
  ec43541_9919_1_228 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_232 :
    Nat :=
  ec43541_9919_1_230 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_233 :
    Nat :=
  ec43541_9919_1_7 ec43541_9919_1_225

@[reducible] noncomputable def _root_.ec43541_9919_1_235 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_14

@[reducible] noncomputable def _root_.ec43541_9919_1_236 :
    Nat :=
  Nat.add ec43541_9919_1_185 ec43541_9919_1_161

@[reducible] noncomputable def _root_.ec43541_9919_1_237 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_14

@[reducible] noncomputable def _root_.ec43541_9919_1_238 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_231

@[reducible] noncomputable def _root_.ec43541_9919_1_240 :
    Nat :=
  Nat.add ec43541_9919_1_165 ec43541_9919_1_186

@[reducible] noncomputable def _root_.ec43541_9919_1_243 :
    Nat :=
  Nat.add ec43541_9919_1_156 ec43541_9919_1_194

@[reducible] noncomputable def _root_.ec43541_9919_1_244 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_27

@[reducible] noncomputable def _root_.ec43541_9919_1_245 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_27

@[reducible] noncomputable def _root_.ec43541_9919_1_246 :
    Nat :=
  ec43541_9919_1_12 ec43541_9919_1_238

@[reducible] noncomputable def _root_.ec43541_9919_1_247 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_50

@[reducible] noncomputable def _root_.ec43541_9919_1_248 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_50

@[reducible] noncomputable def _root_.ec43541_9919_1_249 :
    Nat :=
  Nat.add ec43541_9919_1_206 ec43541_9919_1_137

@[reducible] noncomputable def _root_.ec43541_9919_1_250 :
    Nat :=
  Nat.add ec43541_9919_1_218 ec43541_9919_1_116

@[reducible] noncomputable def _root_.ec43541_9919_1_251 :
    Nat :=
  Nat.add ec43541_9919_1_104 ec43541_9919_1_216

@[reducible] noncomputable def _root_.ec43541_9919_1_252 :
    Nat :=
  Nat.add ec43541_9919_1_204 ec43541_9919_1_157

@[reducible] noncomputable def _root_.ec43541_9919_1_254 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_97

@[reducible] noncomputable def _root_.ec43541_9919_1_255 :
    Nat :=
  Nat.mul (nat_lit 1) ec43541_9919_1_247

@[reducible] noncomputable def _root_.ec43541_9919_1_256 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_97

@[reducible] noncomputable def _root_.ec43541_9919_1_257 :
    Nat :=
  Nat.add ec43541_9919_1_207 ec43541_9919_1_175

@[reducible] noncomputable def _root_.ec43541_9919_1_258 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_147

@[reducible] noncomputable def _root_.ec43541_9919_1_259 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_147

@[reducible] noncomputable def _root_.ec43541_9919_1_265 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_168

@[reducible] noncomputable def _root_.ec43541_9919_1_266 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_168

@[reducible] noncomputable def _root_.ec43541_9919_1_271 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_177

@[reducible] noncomputable def _root_.ec43541_9919_1_272 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_177

@[reducible] noncomputable def _root_.ec43541_9919_1_273 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_188

@[reducible] noncomputable def _root_.ec43541_9919_1_274 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_188

@[reducible] noncomputable def _root_.ec43541_9919_1_275 :
    Nat :=
  Nat.add ec43541_9919_1_236 ec43541_9919_1_181

@[reducible] noncomputable def _root_.ec43541_9919_1_276 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_190

@[reducible] noncomputable def _root_.ec43541_9919_1_277 :
    Nat :=
  ec43541_9919_1_153 ec43541_9919_1_249

@[reducible] noncomputable def _root_.ec43541_9919_1_278 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_190

@[reducible] noncomputable def _root_.ec43541_9919_1_279 :
    Nat :=
  ec43541_9919_1_173 ec43541_9919_1_252

@[reducible] noncomputable def _root_.ec43541_9919_1_280 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_205

@[reducible] noncomputable def _root_.ec43541_9919_1_281 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_205

@[reducible] noncomputable def _root_.ec43541_9919_1_282 :
    Nat :=
  ec43541_9919_1_183 ec43541_9919_1_250

@[reducible] noncomputable def _root_.ec43541_9919_1_283 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_210

@[reducible] noncomputable def _root_.ec43541_9919_1_284 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_210

@[reducible] noncomputable def _root_.ec43541_9919_1_286 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_284

@[reducible] noncomputable def _root_.ec43541_9919_1_287 :
    Nat :=
  ec43541_9919_1_228 ec43541_9919_1_215

@[reducible] noncomputable def _root_.ec43541_9919_1_288 :
    Nat :=
  Nat.mul (nat_lit 6) ec43541_9919_1_283

@[reducible] noncomputable def _root_.ec43541_9919_1_289 :
    Nat :=
  ec43541_9919_1_230 ec43541_9919_1_215

@[reducible] noncomputable def _root_.ec43541_9919_1_292 :
    Nat :=
  Nat.add ec43541_9919_1_233 ec43541_9919_1_240

@[reducible] noncomputable def _root_.ec43541_9919_1_293 :
    Nat :=
  Nat.add ec43541_9919_1_232 ec43541_9919_1_247

@[reducible] noncomputable def _root_.ec43541_9919_1_294 :
    Nat :=
  ec43541_9919_1_173 ec43541_9919_1_282

@[reducible] noncomputable def _root_.ec43541_9919_1_296 :
    Nat :=
  ec43541_9919_1_12 ec43541_9919_1_293

@[reducible] noncomputable def _root_.ec43541_9919_1_297 :
    Nat :=
  Nat.add ec43541_9919_1_254 ec43541_9919_1_244

@[reducible] noncomputable def _root_.ec43541_9919_1_298 :
    Nat :=
  Nat.add ec43541_9919_1_266 ec43541_9919_1_235

@[reducible] noncomputable def _root_.ec43541_9919_1_299 :
    Nat :=
  Nat.add ec43541_9919_1_224 ec43541_9919_1_275

@[reducible] noncomputable def _root_.ec43541_9919_1_300 :
    Nat :=
  Nat.add ec43541_9919_1_245 ec43541_9919_1_272

@[reducible] noncomputable def _root_.ec43541_9919_1_301 :
    Nat :=
  Nat.add ec43541_9919_1_258 ec43541_9919_1_265

@[reducible] noncomputable def _root_.ec43541_9919_1_302 :
    Nat :=
  Nat.add ec43541_9919_1_237 ec43541_9919_1_286

@[reducible] noncomputable def _root_.ec43541_9919_1_303 :
    Nat :=
  Nat.add ec43541_9919_1_248 ec43541_9919_1_284

@[reducible] noncomputable def _root_.ec43541_9919_1_304 :
    Nat :=
  ec43541_9919_1_7 ec43541_9919_1_303

@[reducible] noncomputable def _root_.ec43541_9919_1_305 :
    Nat :=
  Nat.add ec43541_9919_1_287 ec43541_9919_1_255

@[reducible] noncomputable def _root_.ec43541_9919_1_306 :
    Nat :=
  Nat.add ec43541_9919_1_274 ec43541_9919_1_276

@[reducible] noncomputable def _root_.ec43541_9919_1_307 :
    Nat :=
  Nat.add ec43541_9919_1_273 ec43541_9919_1_280

@[reducible] noncomputable def _root_.ec43541_9919_1_308 :
    Nat :=
  Nat.add ec43541_9919_1_288 ec43541_9919_1_281

@[reducible] noncomputable def _root_.ec43541_9919_1_309 :
    Nat :=
  Nat.add ec43541_9919_1_246 ec43541_9919_1_296

@[reducible] noncomputable def _root_.ec43541_9919_1_312 :
    Nat :=
  Nat.add ec43541_9919_1_301 ec43541_9919_1_256

@[reducible] noncomputable def _root_.ec43541_9919_1_313 :
    Nat :=
  Nat.add ec43541_9919_1_289 ec43541_9919_1_298

@[reducible] noncomputable def _root_.ec43541_9919_1_314 :
    Nat :=
  Nat.add ec43541_9919_1_307 ec43541_9919_1_259

@[reducible] noncomputable def _root_.ec43541_9919_1_315 :
    Nat :=
  Nat.add ec43541_9919_1_271 ec43541_9919_1_306

@[reducible] noncomputable def _root_.ec43541_9919_1_316 :
    Nat :=
  Nat.add ec43541_9919_1_278 ec43541_9919_1_305

@[reducible] noncomputable def _root_.ec43541_9919_1_318 :
    Nat :=
  Nat.add ec43541_9919_1_304 ec43541_9919_1_302

@[reducible] noncomputable def _root_.ec43541_9919_1_319 :
    Nat :=
  Nat.add ec43541_9919_1_315 ec43541_9919_1_300

@[reducible] noncomputable def _root_.ec43541_9919_1_320 :
    Nat :=
  Nat.add ec43541_9919_1_316 ec43541_9919_1_309

@[reducible] noncomputable def _root_.ec43541_9919_1_321 :
    Nat :=
  Nat.add ec43541_9919_1_313 ec43541_9919_1_312

@[reducible] noncomputable def _root_.ec43541_9919_1_322 :
    Nat :=
  Nat.add ec43541_9919_1_308 ec43541_9919_1_318

@[reducible] noncomputable def _root_.ec43541_9919_1_323 :
    Nat :=
  Nat.add ec43541_9919_1_297 ec43541_9919_1_319

@[reducible] noncomputable def _root_.ec43541_9919_1_324 :
    Nat :=
  Nat.add ec43541_9919_1_314 ec43541_9919_1_321

@[reducible] noncomputable def _root_.ec43541_9919_1_325 :
    Nat :=
  Nat.add ec43541_9919_1_320 ec43541_9919_1_322

@[reducible] noncomputable def _root_.ec43541_9919_1_326 :
    Nat :=
  Nat.add ec43541_9919_1_324 ec43541_9919_1_323

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

variable {ℓ s : ℕ}

@[reducible] noncomputable def _root_.ec65329_1969_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_5

@[reducible] noncomputable def _root_.ec65329_1969_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_1

@[reducible] noncomputable def _root_.ec65329_1969_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec65329_1969_1_2

@[reducible] noncomputable def _root_.ec65329_1969_1_14 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_1969_1_12

@[reducible] noncomputable def _root_.ec65329_1969_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_1969_1_12

@[reducible] noncomputable def _root_.ec65329_1969_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_10

@[reducible] noncomputable def _root_.ec65329_1969_1_20 :
    Nat :=
  ec65329_1969_1_14 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_9

@[reducible] noncomputable def _root_.ec65329_1969_1_22 :
    Nat :=
  ec65329_1969_1_17 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_27 :
    Nat :=
  ec65329_1969_1_17 ec65329_1969_1_2

@[reducible] noncomputable def _root_.ec65329_1969_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_21

@[reducible] noncomputable def _root_.ec65329_1969_1_29 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_1969_1_22

@[reducible] noncomputable def _root_.ec65329_1969_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_19

@[reducible] noncomputable def _root_.ec65329_1969_1_31 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_1969_1_20

@[reducible] noncomputable def _root_.ec65329_1969_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_28

@[reducible] noncomputable def _root_.ec65329_1969_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_30

@[reducible] noncomputable def _root_.ec65329_1969_1_37 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec65329_1969_1_29

@[reducible] noncomputable def _root_.ec65329_1969_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_35

@[reducible] noncomputable def _root_.ec65329_1969_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_36

@[reducible] noncomputable def _root_.ec65329_1969_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_39

@[reducible] noncomputable def _root_.ec65329_1969_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_38

@[reducible] noncomputable def _root_.ec65329_1969_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_40

@[reducible] noncomputable def _root_.ec65329_1969_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_41

@[reducible] noncomputable def _root_.ec65329_1969_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_43

@[reducible] noncomputable def _root_.ec65329_1969_1_45 :
    Nat :=
  Nat.add ec65329_1969_1_31 ec65329_1969_1_27

@[reducible] noncomputable def _root_.ec65329_1969_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_42

@[reducible] noncomputable def _root_.ec65329_1969_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_47

@[reducible] noncomputable def _root_.ec65329_1969_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_44

@[reducible] noncomputable def _root_.ec65329_1969_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_50

@[reducible] noncomputable def _root_.ec65329_1969_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_48

@[reducible] noncomputable def _root_.ec65329_1969_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) ec65329_1969_1_52

@[reducible] noncomputable def _root_.ec65329_1969_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) ec65329_1969_1_51

@[reducible] noncomputable def _root_.ec65329_1969_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_1969_1_54

@[reducible] noncomputable def _root_.ec65329_1969_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_1969_1_55

@[reducible] noncomputable def _root_.ec65329_1969_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_1969_1_55

@[reducible] noncomputable def _root_.ec65329_1969_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_1969_1_54

@[reducible] noncomputable def _root_.ec65329_1969_1_60 :
    Nat :=
  ec65329_1969_1_58 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_61 :
    Nat :=
  ec65329_1969_1_59 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_62 :
    Nat :=
  ec65329_1969_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_63 :
    Nat :=
  ec65329_1969_1_56 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_64 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_5

@[reducible] noncomputable def _root_.ec65329_1969_1_65 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_1

@[reducible] noncomputable def _root_.ec65329_1969_1_66 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_5

@[reducible] noncomputable def _root_.ec65329_1969_1_67 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_1

@[reducible] noncomputable def _root_.ec65329_1969_1_68 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_9

@[reducible] noncomputable def _root_.ec65329_1969_1_69 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_1969_1_67

@[reducible] noncomputable def _root_.ec65329_1969_1_70 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_10

@[reducible] noncomputable def _root_.ec65329_1969_1_71 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_1969_1_64

@[reducible] noncomputable def _root_.ec65329_1969_1_72 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_9

@[reducible] noncomputable def _root_.ec65329_1969_1_73 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_10

@[reducible] noncomputable def _root_.ec65329_1969_1_75 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_21

@[reducible] noncomputable def _root_.ec65329_1969_1_76 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_19

@[reducible] noncomputable def _root_.ec65329_1969_1_77 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_21

@[reducible] noncomputable def _root_.ec65329_1969_1_78 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_19

@[reducible] noncomputable def _root_.ec65329_1969_1_79 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_71

@[reducible] noncomputable def _root_.ec65329_1969_1_80 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_69

@[reducible] noncomputable def _root_.ec65329_1969_1_81 :
    Nat → Nat :=
  Nat.add ec65329_1969_1_77

@[reducible] noncomputable def _root_.ec65329_1969_1_82 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_28

@[reducible] noncomputable def _root_.ec65329_1969_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_1969_1_75

@[reducible] noncomputable def _root_.ec65329_1969_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_1969_1_78

@[reducible] noncomputable def _root_.ec65329_1969_1_85 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_28

@[reducible] noncomputable def _root_.ec65329_1969_1_86 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_30

@[reducible] noncomputable def _root_.ec65329_1969_1_87 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_30

@[reducible] noncomputable def _root_.ec65329_1969_1_88 :
    Nat :=
  Nat.mul (nat_lit 6) ec65329_1969_1_86

@[reducible] noncomputable def _root_.ec65329_1969_1_89 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_36

@[reducible] noncomputable def _root_.ec65329_1969_1_90 :
    Nat :=
  Nat.mul (nat_lit 6) ec65329_1969_1_82

@[reducible] noncomputable def _root_.ec65329_1969_1_91 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_35

@[reducible] noncomputable def _root_.ec65329_1969_1_92 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_36

@[reducible] noncomputable def _root_.ec65329_1969_1_93 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_35

@[reducible] noncomputable def _root_.ec65329_1969_1_94 :
    Nat :=
  ec65329_1969_1_4 ec65329_1969_1_84

@[reducible] noncomputable def _root_.ec65329_1969_1_95 :
    Nat :=
  ec65329_1969_1_4 ec65329_1969_1_83

@[reducible] noncomputable def _root_.ec65329_1969_1_96 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_38

@[reducible] noncomputable def _root_.ec65329_1969_1_97 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_39

@[reducible] noncomputable def _root_.ec65329_1969_1_98 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_38

@[reducible] noncomputable def _root_.ec65329_1969_1_99 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_39

@[reducible] noncomputable def _root_.ec65329_1969_1_101 :
    Nat → Nat :=
  Nat.add ec65329_1969_1_99

@[reducible] noncomputable def _root_.ec65329_1969_1_102 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_41

@[reducible] noncomputable def _root_.ec65329_1969_1_103 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_40

@[reducible] noncomputable def _root_.ec65329_1969_1_104 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_41

@[reducible] noncomputable def _root_.ec65329_1969_1_105 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_40

@[reducible] noncomputable def _root_.ec65329_1969_1_106 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_43

@[reducible] noncomputable def _root_.ec65329_1969_1_107 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_42

@[reducible] noncomputable def _root_.ec65329_1969_1_108 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_43

@[reducible] noncomputable def _root_.ec65329_1969_1_109 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_42

@[reducible] noncomputable def _root_.ec65329_1969_1_110 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_44

@[reducible] noncomputable def _root_.ec65329_1969_1_111 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_44

@[reducible] noncomputable def _root_.ec65329_1969_1_112 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_47

@[reducible] noncomputable def _root_.ec65329_1969_1_113 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_47

@[reducible] noncomputable def _root_.ec65329_1969_1_114 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_48

@[reducible] noncomputable def _root_.ec65329_1969_1_115 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_48

@[reducible] noncomputable def _root_.ec65329_1969_1_116 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_50

@[reducible] noncomputable def _root_.ec65329_1969_1_117 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_50

@[reducible] noncomputable def _root_.ec65329_1969_1_118 :
    Nat :=
  ec65329_1969_1_57 ec65329_1969_1_51

@[reducible] noncomputable def _root_.ec65329_1969_1_119 :
    Nat :=
  ec65329_1969_1_59 ec65329_1969_1_52

@[reducible] noncomputable def _root_.ec65329_1969_1_120 :
    Nat :=
  ec65329_1969_1_56 ec65329_1969_1_52

@[reducible] noncomputable def _root_.ec65329_1969_1_121 :
    Nat :=
  ec65329_1969_1_58 ec65329_1969_1_51

@[reducible] noncomputable def _root_.ec65329_1969_1_123 :
    Nat :=
  Nat.add ec65329_1969_1_60 ec65329_1969_1_68

@[reducible] noncomputable def _root_.ec65329_1969_1_124 :
    Nat :=
  Nat.add ec65329_1969_1_63 ec65329_1969_1_73

@[reducible] noncomputable def _root_.ec65329_1969_1_125 :
    Nat :=
  ec65329_1969_1_101 ec65329_1969_1_61

@[reducible] noncomputable def _root_.ec65329_1969_1_126 :
    Nat :=
  Nat.add ec65329_1969_1_66 ec65329_1969_1_91

@[reducible] noncomputable def _root_.ec65329_1969_1_127 :
    Nat :=
  Nat.add ec65329_1969_1_65 ec65329_1969_1_92

@[reducible] noncomputable def _root_.ec65329_1969_1_128 :
    Nat :=
  Nat.add ec65329_1969_1_96 ec65329_1969_1_62

@[reducible] noncomputable def _root_.ec65329_1969_1_129 :
    Nat :=
  Nat.add ec65329_1969_1_88 ec65329_1969_1_70

@[reducible] noncomputable def _root_.ec65329_1969_1_130 :
    Nat :=
  Nat.add ec65329_1969_1_90 ec65329_1969_1_72

@[reducible] noncomputable def _root_.ec65329_1969_1_131 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_127

@[reducible] noncomputable def _root_.ec65329_1969_1_132 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_126

@[reducible] noncomputable def _root_.ec65329_1969_1_133 :
    Nat :=
  Nat.add ec65329_1969_1_76 ec65329_1969_1_97

@[reducible] noncomputable def _root_.ec65329_1969_1_134 :
    Nat :=
  Nat.add ec65329_1969_1_89 ec65329_1969_1_87

@[reducible] noncomputable def _root_.ec65329_1969_1_135 :
    Nat :=
  ec65329_1969_1_81 ec65329_1969_1_98

@[reducible] noncomputable def _root_.ec65329_1969_1_136 :
    Nat :=
  Nat.add ec65329_1969_1_79 ec65329_1969_1_95

@[reducible] noncomputable def _root_.ec65329_1969_1_137 :
    Nat :=
  Nat.add ec65329_1969_1_93 ec65329_1969_1_85

@[reducible] noncomputable def _root_.ec65329_1969_1_138 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_137

@[reducible] noncomputable def _root_.ec65329_1969_1_139 :
    Nat :=
  ec65329_1969_1_3 ec65329_1969_1_134

@[reducible] noncomputable def _root_.ec65329_1969_1_140 :
    Nat :=
  ec65329_1969_1_4 ec65329_1969_1_133

@[reducible] noncomputable def _root_.ec65329_1969_1_141 :
    Nat :=
  ec65329_1969_1_81 ec65329_1969_1_118

@[reducible] noncomputable def _root_.ec65329_1969_1_142 :
    Nat :=
  ec65329_1969_1_101 ec65329_1969_1_114

@[reducible] noncomputable def _root_.ec65329_1969_1_143 :
    Nat :=
  Nat.add ec65329_1969_1_106 ec65329_1969_1_110

@[reducible] noncomputable def _root_.ec65329_1969_1_144 :
    Nat :=
  Nat.add ec65329_1969_1_104 ec65329_1969_1_116

@[reducible] noncomputable def _root_.ec65329_1969_1_145 :
    Nat :=
  Nat.add ec65329_1969_1_109 ec65329_1969_1_112

@[reducible] noncomputable def _root_.ec65329_1969_1_146 :
    Nat :=
  Nat.add ec65329_1969_1_105 ec65329_1969_1_119

@[reducible] noncomputable def _root_.ec65329_1969_1_147 :
    Nat :=
  Nat.add ec65329_1969_1_115 ec65329_1969_1_120

@[reducible] noncomputable def _root_.ec65329_1969_1_148 :
    Nat :=
  Nat.add ec65329_1969_1_117 ec65329_1969_1_121

@[reducible] noncomputable def _root_.ec65329_1969_1_149 :
    Nat :=
  Nat.add ec65329_1969_1_123 ec65329_1969_1_108

@[reducible] noncomputable def _root_.ec65329_1969_1_150 :
    Nat :=
  Nat.add ec65329_1969_1_124 ec65329_1969_1_107

@[reducible] noncomputable def _root_.ec65329_1969_1_151 :
    Nat :=
  Nat.add ec65329_1969_1_80 ec65329_1969_1_131

@[reducible] noncomputable def _root_.ec65329_1969_1_152 :
    Nat :=
  Nat.add ec65329_1969_1_143 ec65329_1969_1_102

@[reducible] noncomputable def _root_.ec65329_1969_1_153 :
    Nat :=
  Nat.add ec65329_1969_1_145 ec65329_1969_1_103

@[reducible] noncomputable def _root_.ec65329_1969_1_154 :
    Nat :=
  Nat.add ec65329_1969_1_148 ec65329_1969_1_111

@[reducible] noncomputable def _root_.ec65329_1969_1_155 :
    Nat :=
  Nat.add ec65329_1969_1_147 ec65329_1969_1_113

@[reducible] noncomputable def _root_.ec65329_1969_1_156 :
    Nat :=
  Nat.add ec65329_1969_1_94 ec65329_1969_1_151

@[reducible] noncomputable def _root_.ec65329_1969_1_157 :
    Nat :=
  Nat.add ec65329_1969_1_129 ec65329_1969_1_139

@[reducible] noncomputable def _root_.ec65329_1969_1_158 :
    Nat :=
  Nat.add ec65329_1969_1_130 ec65329_1969_1_138

@[reducible] noncomputable def _root_.ec65329_1969_1_159 :
    Nat :=
  Nat.add ec65329_1969_1_135 ec65329_1969_1_136

@[reducible] noncomputable def _root_.ec65329_1969_1_160 :
    Nat :=
  Nat.add ec65329_1969_1_132 ec65329_1969_1_158

@[reducible] noncomputable def _root_.ec65329_1969_1_161 :
    Nat :=
  Nat.add ec65329_1969_1_152 ec65329_1969_1_144

@[reducible] noncomputable def _root_.ec65329_1969_1_162 :
    Nat :=
  Nat.add ec65329_1969_1_140 ec65329_1969_1_157

@[reducible] noncomputable def _root_.ec65329_1969_1_163 :
    Nat :=
  Nat.add ec65329_1969_1_153 ec65329_1969_1_146

@[reducible] noncomputable def _root_.ec65329_1969_1_164 :
    Nat :=
  Nat.add ec65329_1969_1_141 ec65329_1969_1_154

@[reducible] noncomputable def _root_.ec65329_1969_1_165 :
    Nat :=
  Nat.add ec65329_1969_1_142 ec65329_1969_1_155

@[reducible] noncomputable def _root_.ec65329_1969_1_166 :
    Nat :=
  Nat.add ec65329_1969_1_128 ec65329_1969_1_164

@[reducible] noncomputable def _root_.ec65329_1969_1_167 :
    Nat :=
  Nat.add ec65329_1969_1_125 ec65329_1969_1_165

@[reducible] noncomputable def _root_.ec65329_1969_1_168 :
    Nat :=
  Nat.add ec65329_1969_1_149 ec65329_1969_1_161

@[reducible] noncomputable def _root_.ec65329_1969_1_169 :
    Nat :=
  Nat.add ec65329_1969_1_150 ec65329_1969_1_163

@[reducible] noncomputable def _root_.ec65329_1969_1_170 :
    Nat :=
  Nat.add ec65329_1969_1_159 ec65329_1969_1_160

@[reducible] noncomputable def _root_.ec65329_1969_1_171 :
    Nat :=
  Nat.add ec65329_1969_1_156 ec65329_1969_1_162

@[reducible] noncomputable def _root_.ec65329_1969_1_172 :
    Nat :=
  Nat.add ec65329_1969_1_166 ec65329_1969_1_168

@[reducible] noncomputable def _root_.ec65329_1969_1_173 :
    Nat :=
  Nat.add ec65329_1969_1_167 ec65329_1969_1_169

@[reducible] noncomputable def _root_.ec65329_3529_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_7 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3529_1_2

@[reducible] noncomputable def _root_.ec65329_3529_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec65329_3529_1_4

@[reducible] noncomputable def _root_.ec65329_3529_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3529_1_0

@[reducible] noncomputable def _root_.ec65329_3529_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_7 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_3

@[reducible] noncomputable def _root_.ec65329_3529_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_17

@[reducible] noncomputable def _root_.ec65329_3529_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_17

@[reducible] noncomputable def _root_.ec65329_3529_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_20

@[reducible] noncomputable def _root_.ec65329_3529_1_27 :
    Nat :=
  ec65329_3529_1_24 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3529_1_15

@[reducible] noncomputable def _root_.ec65329_3529_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec65329_3529_1_16

@[reducible] noncomputable def _root_.ec65329_3529_1_31 :
    Nat :=
  Nat.add ec65329_3529_1_14 (nat_lit 0)

@[reducible] noncomputable def _root_.ec65329_3529_1_32 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3529_1_19

@[reducible] noncomputable def _root_.ec65329_3529_1_33 :
    Nat :=
  ec65329_3529_1_25 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_30

@[reducible] noncomputable def _root_.ec65329_3529_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_28

@[reducible] noncomputable def _root_.ec65329_3529_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_28

@[reducible] noncomputable def _root_.ec65329_3529_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_30

@[reducible] noncomputable def _root_.ec65329_3529_1_40 :
    Nat :=
  ec65329_3529_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_41 :
    Nat :=
  ec65329_3529_1_35 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_42 :
    Nat :=
  ec65329_3529_1_37 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_43 :
    Nat :=
  ec65329_3529_1_34 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_26

@[reducible] noncomputable def _root_.ec65329_3529_1_45 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3529_1_33

@[reducible] noncomputable def _root_.ec65329_3529_1_46 :
    Nat :=
  ec65329_3529_1_24 ec65329_3529_1_0

@[reducible] noncomputable def _root_.ec65329_3529_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3529_1_27

@[reducible] noncomputable def _root_.ec65329_3529_1_48 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def _root_.ec65329_3529_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992))

@[reducible] noncomputable def _root_.ec65329_3529_1_50 :
    Nat :=
  ec65329_3529_1_39 ec65329_3529_1_4

@[reducible] noncomputable def _root_.ec65329_3529_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec65329_3529_1_52 :
    Nat :=
  ec65329_3529_1_35 ec65329_3529_1_2

@[reducible] noncomputable def _root_.ec65329_3529_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec65329_3529_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_44

@[reducible] noncomputable def _root_.ec65329_3529_1_55 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec65329_3529_1_47

@[reducible] noncomputable def _root_.ec65329_3529_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_54

@[reducible] noncomputable def _root_.ec65329_3529_1_57 :
    Nat :=
  ec65329_3529_1_35 ec65329_3529_1_15

@[reducible] noncomputable def _root_.ec65329_3529_1_58 :
    Nat :=
  ec65329_3529_1_37 ec65329_3529_1_15

@[reducible] noncomputable def _root_.ec65329_3529_1_59 :
    Nat :=
  ec65329_3529_1_34 ec65329_3529_1_16

@[reducible] noncomputable def _root_.ec65329_3529_1_60 :
    Nat :=
  ec65329_3529_1_39 ec65329_3529_1_16

@[reducible] noncomputable def _root_.ec65329_3529_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_56

@[reducible] noncomputable def _root_.ec65329_3529_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_61

@[reducible] noncomputable def _root_.ec65329_3529_1_63 :
    Nat :=
  Nat.add ec65329_3529_1_45 ec65329_3529_1_46

@[reducible] noncomputable def _root_.ec65329_3529_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_62

@[reducible] noncomputable def _root_.ec65329_3529_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_64

@[reducible] noncomputable def _root_.ec65329_3529_1_68 :
    Nat :=
  Nat.add ec65329_3529_1_52 ec65329_3529_1_41

@[reducible] noncomputable def _root_.ec65329_3529_1_71 :
    Nat :=
  Nat.add ec65329_3529_1_57 ec65329_3529_1_42

@[reducible] noncomputable def _root_.ec65329_3529_1_72 :
    Nat :=
  Nat.add ec65329_3529_1_40 ec65329_3529_1_59

@[reducible] noncomputable def _root_.ec65329_3529_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_67

@[reducible] noncomputable def _root_.ec65329_3529_1_74 :
    Nat :=
  Nat.add ec65329_3529_1_59 ec65329_3529_1_43

@[reducible] noncomputable def _root_.ec65329_3529_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_73

@[reducible] noncomputable def _root_.ec65329_3529_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_75

@[reducible] noncomputable def _root_.ec65329_3529_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_76

@[reducible] noncomputable def _root_.ec65329_3529_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_77

@[reducible] noncomputable def _root_.ec65329_3529_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_78

@[reducible] noncomputable def _root_.ec65329_3529_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_79

@[reducible] noncomputable def _root_.ec65329_3529_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_79

@[reducible] noncomputable def _root_.ec65329_3529_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3529_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec65329_3529_1_0 ec65329_3529_1_65 ec65329_3529_1_48

@[reducible] noncomputable def _root_.ec65329_3529_1_83 :
    Nat :=
  Nat.add ec65329_3529_1_50 ec65329_3529_1_74

@[reducible] noncomputable def _root_.ec65329_3529_1_84 :
    Nat :=
  ec65329_3529_1_80 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_85 :
    Nat :=
  Nat.add ec65329_3529_1_68 ec65329_3529_1_58

@[reducible] noncomputable def _root_.ec65329_3529_1_86 :
    Nat :=
  ec65329_3529_1_81 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_87 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_3

@[reducible] noncomputable def _root_.ec65329_3529_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec65329_3529_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_3 ec65329_3529_1_66 ec65329_3529_1_49

@[reducible] noncomputable def _root_.ec65329_3529_1_89 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3529_1_86

@[reducible] noncomputable def _root_.ec65329_3529_1_90 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_3

@[reducible] noncomputable def _root_.ec65329_3529_1_91 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_20

@[reducible] noncomputable def _root_.ec65329_3529_1_92 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3529_1_87

@[reducible] noncomputable def _root_.ec65329_3529_1_93 :
    Nat :=
  Nat.mul (nat_lit 1) ec65329_3529_1_90

@[reducible] noncomputable def _root_.ec65329_3529_1_94 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_20

@[reducible] noncomputable def _root_.ec65329_3529_1_95 :
    Nat :=
  ec65329_3529_1_6 ec65329_3529_1_89

@[reducible] noncomputable def _root_.ec65329_3529_1_96 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_26

@[reducible] noncomputable def _root_.ec65329_3529_1_97 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_26

@[reducible] noncomputable def _root_.ec65329_3529_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82

@[reducible] noncomputable def _root_.ec65329_3529_1_102 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_44

@[reducible] noncomputable def _root_.ec65329_3529_1_103 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_44

@[reducible] noncomputable def _root_.ec65329_3529_1_104 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_54

@[reducible] noncomputable def _root_.ec65329_3529_1_105 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_54

@[reducible] noncomputable def _root_.ec65329_3529_1_106 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_56

@[reducible] noncomputable def _root_.ec65329_3529_1_107 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_56

@[reducible] noncomputable def _root_.ec65329_3529_1_108 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3529_1_104

@[reducible] noncomputable def _root_.ec65329_3529_1_109 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_61

@[reducible] noncomputable def _root_.ec65329_3529_1_110 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_61

@[reducible] noncomputable def _root_.ec65329_3529_1_111 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_62

@[reducible] noncomputable def _root_.ec65329_3529_1_112 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_62

@[reducible] noncomputable def _root_.ec65329_3529_1_113 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_64

@[reducible] noncomputable def _root_.ec65329_3529_1_114 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_64

@[reducible] noncomputable def _root_.ec65329_3529_1_115 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_67

@[reducible] noncomputable def _root_.ec65329_3529_1_116 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_67

@[reducible] noncomputable def _root_.ec65329_3529_1_117 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_73

@[reducible] noncomputable def _root_.ec65329_3529_1_118 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_73

@[reducible] noncomputable def _root_.ec65329_3529_1_119 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_75

@[reducible] noncomputable def _root_.ec65329_3529_1_120 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_75

@[reducible] noncomputable def _root_.ec65329_3529_1_121 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_76

@[reducible] noncomputable def _root_.ec65329_3529_1_122 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_76

@[reducible] noncomputable def _root_.ec65329_3529_1_123 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_77

@[reducible] noncomputable def _root_.ec65329_3529_1_124 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3529_1_122

@[reducible] noncomputable def _root_.ec65329_3529_1_125 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_77

@[reducible] noncomputable def _root_.ec65329_3529_1_126 :
    Nat :=
  ec65329_3529_1_80 ec65329_3529_1_78

@[reducible] noncomputable def _root_.ec65329_3529_1_127 :
    Nat :=
  ec65329_3529_1_81 ec65329_3529_1_78

@[reducible] noncomputable def _root_.ec65329_3529_1_128 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3529_1_127

@[reducible] noncomputable def _root_.ec65329_3529_1_129 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3529_1_126

@[reducible] noncomputable def _root_.ec65329_3529_1_130 :
    Nat :=
  Nat.add ec65329_3529_1_84 ec65329_3529_1_90

@[reducible] noncomputable def _root_.ec65329_3529_1_131 :
    Nat :=
  ec65329_3529_1_6 ec65329_3529_1_130

@[reducible] noncomputable def _root_.ec65329_3529_1_132 :
    Nat :=
  Nat.add ec65329_3529_1_97 ec65329_3529_1_103

@[reducible] noncomputable def _root_.ec65329_3529_1_133 :
    Nat :=
  Nat.add ec65329_3529_1_108 ec65329_3529_1_96

@[reducible] noncomputable def _root_.ec65329_3529_1_134 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_133

@[reducible] noncomputable def _root_.ec65329_3529_1_135 :
    Nat :=
  Nat.add ec65329_3529_1_94 ec65329_3529_1_116

@[reducible] noncomputable def _root_.ec65329_3529_1_136 :
    Nat :=
  Nat.add ec65329_3529_1_109 ec65329_3529_1_105

@[reducible] noncomputable def _root_.ec65329_3529_1_137 :
    Nat :=
  Nat.add ec65329_3529_1_117 ec65329_3529_1_93

@[reducible] noncomputable def _root_.ec65329_3529_1_138 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_136

@[reducible] noncomputable def _root_.ec65329_3529_1_139 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_135

@[reducible] noncomputable def _root_.ec65329_3529_1_140 :
    Nat :=
  Nat.add ec65329_3529_1_114 ec65329_3529_1_105

@[reducible] noncomputable def _root_.ec65329_3529_1_141 :
    Nat :=
  Nat.add ec65329_3529_1_87 ec65329_3529_1_121

@[reducible] noncomputable def _root_.ec65329_3529_1_142 :
    Nat :=
  Nat.add ec65329_3529_1_110 ec65329_3529_1_111

@[reducible] noncomputable def _root_.ec65329_3529_1_143 :
    Nat :=
  Nat.add ec65329_3529_1_118 ec65329_3529_1_102

@[reducible] noncomputable def _root_.ec65329_3529_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec65329_3529_1_141

@[reducible] noncomputable def _root_.ec65329_3529_1_145 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_140

@[reducible] noncomputable def _root_.ec65329_3529_1_146 :
    Nat :=
  Nat.add ec65329_3529_1_115 ec65329_3529_1_107

@[reducible] noncomputable def _root_.ec65329_3529_1_147 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_143

@[reducible] noncomputable def _root_.ec65329_3529_1_148 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_146

@[reducible] noncomputable def _root_.ec65329_3529_1_149 :
    Nat :=
  Nat.add ec65329_3529_1_92 ec65329_3529_1_128

@[reducible] noncomputable def _root_.ec65329_3529_1_150 :
    Nat :=
  Nat.add ec65329_3529_1_120 ec65329_3529_1_113

@[reducible] noncomputable def _root_.ec65329_3529_1_151 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_150

@[reducible] noncomputable def _root_.ec65329_3529_1_153 :
    Nat :=
  Nat.add ec65329_3529_1_132 ec65329_3529_1_91

@[reducible] noncomputable def _root_.ec65329_3529_1_154 :
    Nat :=
  Nat.add ec65329_3529_1_124 ec65329_3529_1_123

@[reducible] noncomputable def _root_.ec65329_3529_1_155 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_153

@[reducible] noncomputable def _root_.ec65329_3529_1_156 :
    Nat :=
  Nat.add ec65329_3529_1_129 ec65329_3529_1_125

@[reducible] noncomputable def _root_.ec65329_3529_1_157 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_156

@[reducible] noncomputable def _root_.ec65329_3529_1_158 :
    Nat :=
  Nat.add ec65329_3529_1_147 ec65329_3529_1_95

@[reducible] noncomputable def _root_.ec65329_3529_1_159 :
    Nat :=
  Nat.add ec65329_3529_1_106 ec65329_3529_1_142

@[reducible] noncomputable def _root_.ec65329_3529_1_160 :
    Nat :=
  Nat.add ec65329_3529_1_112 ec65329_3529_1_137

@[reducible] noncomputable def _root_.ec65329_3529_1_161 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_160

@[reducible] noncomputable def _root_.ec65329_3529_1_162 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_159

@[reducible] noncomputable def _root_.ec65329_3529_1_163 :
    Nat :=
  Nat.add ec65329_3529_1_131 ec65329_3529_1_148

@[reducible] noncomputable def _root_.ec65329_3529_1_164 :
    Nat :=
  Nat.add ec65329_3529_1_154 ec65329_3529_1_119

@[reducible] noncomputable def _root_.ec65329_3529_1_165 :
    Nat :=
  ec65329_3529_1_1 ec65329_3529_1_164

@[reducible] noncomputable def _root_.ec65329_3529_1_166 :
    Nat :=
  Nat.add ec65329_3529_1_145 ec65329_3529_1_138

@[reducible] noncomputable def _root_.ec65329_3529_1_167 :
    Nat :=
  Nat.add ec65329_3529_1_134 ec65329_3529_1_151

@[reducible] noncomputable def _root_.ec65329_3529_1_168 :
    Nat :=
  Nat.add ec65329_3529_1_157 ec65329_3529_1_149

@[reducible] noncomputable def _root_.ec65329_3529_1_169 :
    Nat :=
  Nat.add ec65329_3529_1_162 ec65329_3529_1_139

@[reducible] noncomputable def _root_.ec65329_3529_1_170 :
    Nat :=
  Nat.add ec65329_3529_1_155 ec65329_3529_1_161

@[reducible] noncomputable def _root_.ec65329_3529_1_171 :
    Nat :=
  Nat.add ec65329_3529_1_165 ec65329_3529_1_144

@[reducible] noncomputable def _root_.ec65329_3529_1_172 :
    Nat :=
  Nat.add ec65329_3529_1_158 ec65329_3529_1_163

@[reducible] noncomputable def _root_.ec65329_3529_1_173 :
    Nat :=
  Nat.add ec65329_3529_1_168 ec65329_3529_1_166

@[reducible] noncomputable def _root_.ec65329_3529_1_174 :
    Nat :=
  Nat.add ec65329_3529_1_167 ec65329_3529_1_171

@[reducible] noncomputable def _root_.ec65329_3529_1_175 :
    Nat :=
  Nat.add ec65329_3529_1_169 ec65329_3529_1_170

@[reducible] noncomputable def _root_.ec65329_3529_1_176 :
    Nat :=
  Nat.add ec65329_3529_1_172 ec65329_3529_1_174

@[reducible] noncomputable def _root_.ec65329_3529_1_177 :
    Nat :=
  Nat.add ec65329_3529_1_173 ec65329_3529_1_175

@[reducible] noncomputable def _root_.ec65329_3861_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8080) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_8 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3861_1_3

@[reducible] noncomputable def _root_.ec65329_3861_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec65329_3861_1_2

@[reducible] noncomputable def _root_.ec65329_3861_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_9

@[reducible] noncomputable def _root_.ec65329_3861_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3861_1_1

@[reducible] noncomputable def _root_.ec65329_3861_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_4

@[reducible] noncomputable def _root_.ec65329_3861_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec65329_3861_1_11

@[reducible] noncomputable def _root_.ec65329_3861_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec65329_3861_1_12

@[reducible] noncomputable def _root_.ec65329_3861_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec65329_3861_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec65329_3861_1_11

@[reducible] noncomputable def _root_.ec65329_3861_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8080) ec65329_3861_1_7

@[reducible] noncomputable def _root_.ec65329_3861_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2212) ec65329_3861_1_4

@[reducible] noncomputable def _root_.ec65329_3861_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec65329_3861_1_10

@[reducible] noncomputable def _root_.ec65329_3861_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_20

@[reducible] noncomputable def _root_.ec65329_3861_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_20

@[reducible] noncomputable def _root_.ec65329_3861_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec65329_3861_1_28

@[reducible] noncomputable def _root_.ec65329_3861_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec65329_3861_1_18

@[reducible] noncomputable def _root_.ec65329_3861_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_21

@[reducible] noncomputable def _root_.ec65329_3861_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8080) ec65329_3861_1_26

@[reducible] noncomputable def _root_.ec65329_3861_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec65329_3861_1_23

@[reducible] noncomputable def _root_.ec65329_3861_1_42 :
    Nat :=
  ec65329_3861_1_34 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec65329_3861_1_24

@[reducible] noncomputable def _root_.ec65329_3861_1_44 :
    Nat :=
  ec65329_3861_1_33 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3861_1_17

@[reducible] noncomputable def _root_.ec65329_3861_1_46 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2212) ec65329_3861_1_21

@[reducible] noncomputable def _root_.ec65329_3861_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_19

@[reducible] noncomputable def _root_.ec65329_3861_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_40

@[reducible] noncomputable def _root_.ec65329_3861_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_45

@[reducible] noncomputable def _root_.ec65329_3861_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_38

@[reducible] noncomputable def _root_.ec65329_3861_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_40

@[reducible] noncomputable def _root_.ec65329_3861_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_37

@[reducible] noncomputable def _root_.ec65329_3861_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_43

@[reducible] noncomputable def _root_.ec65329_3861_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_37

@[reducible] noncomputable def _root_.ec65329_3861_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_36

@[reducible] noncomputable def _root_.ec65329_3861_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_43

@[reducible] noncomputable def _root_.ec65329_3861_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_36

@[reducible] noncomputable def _root_.ec65329_3861_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_38

@[reducible] noncomputable def _root_.ec65329_3861_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_45

@[reducible] noncomputable def _root_.ec65329_3861_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_44

@[reducible] noncomputable def _root_.ec65329_3861_1_65 :
    Nat :=
  ec65329_3861_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_66 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3861_1_42

@[reducible] noncomputable def _root_.ec65329_3861_1_67 :
    Nat :=
  ec65329_3861_1_50 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2212) ec65329_3861_1_38

@[reducible] noncomputable def _root_.ec65329_3861_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec65329_3861_1_41

@[reducible] noncomputable def _root_.ec65329_3861_1_70 :
    Nat :=
  ec65329_3861_1_62 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_71 :
    Nat :=
  ec65329_3861_1_52 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_72 :
    Nat :=
  ec65329_3861_1_54 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_73 :
    Nat :=
  ec65329_3861_1_48 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_74 :
    Nat :=
  ec65329_3861_1_55 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_75 :
    Nat :=
  ec65329_3861_1_33 ec65329_3861_1_1

@[reducible] noncomputable def _root_.ec65329_3861_1_76 :
    Nat :=
  ec65329_3861_1_49 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_77 :
    Nat :=
  ec65329_3861_1_56 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_47

@[reducible] noncomputable def _root_.ec65329_3861_1_79 :
    Nat :=
  ec65329_3861_1_58 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_81 :
    Nat :=
  ec65329_3861_1_53 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_82 :
    Nat :=
  ec65329_3861_1_51 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_87 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) ec65329_3861_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec65329_3861_1_41

@[reducible] noncomputable def _root_.ec65329_3861_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_69

@[reducible] noncomputable def _root_.ec65329_3861_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_69

@[reducible] noncomputable def _root_.ec65329_3861_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3861_1_78

@[reducible] noncomputable def _root_.ec65329_3861_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_78

@[reducible] noncomputable def _root_.ec65329_3861_1_92 :
    Nat :=
  ec65329_3861_1_57 ec65329_3861_1_10

@[reducible] noncomputable def _root_.ec65329_3861_1_93 :
    Nat :=
  ec65329_3861_1_91 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_94 :
    Nat :=
  ec65329_3861_1_51 ec65329_3861_1_7

@[reducible] noncomputable def _root_.ec65329_3861_1_95 :
    Nat :=
  ec65329_3861_1_55 ec65329_3861_1_10

@[reducible] noncomputable def _root_.ec65329_3861_1_96 :
    Nat :=
  ec65329_3861_1_49 ec65329_3861_1_3

@[reducible] noncomputable def _root_.ec65329_3861_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def _root_.ec65329_3861_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828))

@[reducible] noncomputable def _root_.ec65329_3861_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec65329_3861_1_69

@[reducible] noncomputable def _root_.ec65329_3861_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

@[reducible] noncomputable def _root_.ec65329_3861_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912))

@[reducible] noncomputable def _root_.ec65329_3861_1_103 :
    Nat :=
  ec65329_3861_1_54 ec65329_3861_1_2

@[reducible] noncomputable def _root_.ec65329_3861_1_104 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_70

@[reducible] noncomputable def _root_.ec65329_3861_1_105 :
    Nat :=
  ec65329_3861_1_52 ec65329_3861_1_2

@[reducible] noncomputable def _root_.ec65329_3861_1_106 :
    Nat :=
  Nat.mul (nat_lit 297) ec65329_3861_1_74

@[reducible] noncomputable def _root_.ec65329_3861_1_107 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_72

@[reducible] noncomputable def _root_.ec65329_3861_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) (nat_lit 1)) :=
  ec65329_3861_1_8 ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892))

@[reducible] noncomputable def _root_.ec65329_3861_1_110 :
    Nat :=
  ec65329_3861_1_89 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_112 :
    Nat :=
  ec65329_3861_1_50 ec65329_3861_1_4

@[reducible] noncomputable def _root_.ec65329_3861_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2212) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2212))

@[reducible] noncomputable def _root_.ec65329_3861_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec65329_3861_1_115 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_79

@[reducible] noncomputable def _root_.ec65329_3861_1_116 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_71

@[reducible] noncomputable def _root_.ec65329_3861_1_117 :
    Nat :=
  ec65329_3861_1_48 ec65329_3861_1_7

@[reducible] noncomputable def _root_.ec65329_3861_1_118 :
    Nat :=
  ec65329_3861_1_53 ec65329_3861_1_12

@[reducible] noncomputable def _root_.ec65329_3861_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def _root_.ec65329_3861_1_121 :
    Nat :=
  ec65329_3861_1_90 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_122 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_73

@[reducible] noncomputable def _root_.ec65329_3861_1_123 :
    Nat :=
  ec65329_3861_1_58 ec65329_3861_1_4

@[reducible] noncomputable def _root_.ec65329_3861_1_124 :
    Nat :=
  ec65329_3861_1_56 ec65329_3861_1_12

@[reducible] noncomputable def _root_.ec65329_3861_1_125 :
    Nat :=
  ec65329_3861_1_62 ec65329_3861_1_3

@[reducible] noncomputable def _root_.ec65329_3861_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8080) (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8080))

@[reducible] noncomputable def _root_.ec65329_3861_1_127 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_67

@[reducible] noncomputable def _root_.ec65329_3861_1_128 :
    Nat :=
  ec65329_3861_1_88 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_129 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec65329_3861_1_64

@[reducible] noncomputable def _root_.ec65329_3861_1_131 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_103

@[reducible] noncomputable def _root_.ec65329_3861_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_128

@[reducible] noncomputable def _root_.ec65329_3861_1_133 :
    Nat :=
  ec65329_3861_1_90 ec65329_3861_1_9

@[reducible] noncomputable def _root_.ec65329_3861_1_134 :
    Nat :=
  ec65329_3861_1_55 ec65329_3861_1_28

@[reducible] noncomputable def _root_.ec65329_3861_1_135 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3861_1_117

@[reducible] noncomputable def _root_.ec65329_3861_1_136 :
    Nat :=
  ec65329_3861_1_91 ec65329_3861_1_9

@[reducible] noncomputable def _root_.ec65329_3861_1_137 :
    Nat :=
  ec65329_3861_1_62 ec65329_3861_1_17

@[reducible] noncomputable def _root_.ec65329_3861_1_138 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_128

@[reducible] noncomputable def _root_.ec65329_3861_1_139 :
    Nat :=
  ec65329_3861_1_89 ec65329_3861_1_11

@[reducible] noncomputable def _root_.ec65329_3861_1_140 :
    Nat :=
  ec65329_3861_1_52 ec65329_3861_1_18

@[reducible] noncomputable def _root_.ec65329_3861_1_141 :
    Nat :=
  ec65329_3861_1_50 ec65329_3861_1_21

@[reducible] noncomputable def _root_.ec65329_3861_1_142 :
    Nat :=
  ec65329_3861_1_53 ec65329_3861_1_24

@[reducible] noncomputable def _root_.ec65329_3861_1_143 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3861_1_112

@[reducible] noncomputable def _root_.ec65329_3861_1_144 :
    Nat :=
  ec65329_3861_1_56 ec65329_3861_1_24

@[reducible] noncomputable def _root_.ec65329_3861_1_145 :
    Nat :=
  Nat.mul (nat_lit 297) ec65329_3861_1_121

@[reducible] noncomputable def _root_.ec65329_3861_1_146 :
    Nat :=
  ec65329_3861_1_54 ec65329_3861_1_18

@[reducible] noncomputable def _root_.ec65329_3861_1_147 :
    Nat :=
  ec65329_3861_1_88 ec65329_3861_1_11

@[reducible] noncomputable def _root_.ec65329_3861_1_148 :
    Nat :=
  ec65329_3861_1_58 ec65329_3861_1_21

@[reducible] noncomputable def _root_.ec65329_3861_1_149 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3861_1_124

@[reducible] noncomputable def _root_.ec65329_3861_1_150 :
    Nat :=
  ec65329_3861_1_51 ec65329_3861_1_26

@[reducible] noncomputable def _root_.ec65329_3861_1_151 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3861_1_94

@[reducible] noncomputable def _root_.ec65329_3861_1_152 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_110

@[reducible] noncomputable def _root_.ec65329_3861_1_153 :
    Nat :=
  ec65329_3861_1_48 ec65329_3861_1_26

@[reducible] noncomputable def _root_.ec65329_3861_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3861_1_125

@[reducible] noncomputable def _root_.ec65329_3861_1_155 :
    Nat :=
  ec65329_3861_1_49 ec65329_3861_1_17

@[reducible] noncomputable def _root_.ec65329_3861_1_156 :
    Nat :=
  ec65329_3861_1_57 ec65329_3861_1_28

@[reducible] noncomputable def _root_.ec65329_3861_1_157 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 424)) ec65329_3861_1_107

@[reducible] noncomputable def _root_.ec65329_3861_1_158 :
    Nat :=
  ec65329_3861_1_91 ec65329_3861_1_19

@[reducible] noncomputable def _root_.ec65329_3861_1_159 :
    Nat :=
  Nat.add ec65329_3861_1_139 (nat_lit 0)

@[reducible] noncomputable def _root_.ec65329_3861_1_160 :
    Nat :=
  Nat.mul (nat_lit 128) ec65329_3861_1_156

@[reducible] noncomputable def _root_.ec65329_3861_1_161 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3861_1_148

@[reducible] noncomputable def _root_.ec65329_3861_1_162 :
    Nat :=
  ec65329_3861_1_88 ec65329_3861_1_23

@[reducible] noncomputable def _root_.ec65329_3861_1_163 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3861_1_142

@[reducible] noncomputable def _root_.ec65329_3861_1_164 :
    Nat :=
  ec65329_3861_1_90 ec65329_3861_1_19

@[reducible] noncomputable def _root_.ec65329_3861_1_165 :
    Nat :=
  ec65329_3861_1_89 ec65329_3861_1_23

@[reducible] noncomputable def _root_.ec65329_3861_1_166 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3861_1_134

@[reducible] noncomputable def _root_.ec65329_3861_1_167 :
    Nat :=
  Nat.mul (nat_lit 425) ec65329_3861_1_139

@[reducible] noncomputable def _root_.ec65329_3861_1_168 :
    Nat :=
  Nat.mul (nat_lit 16) ec65329_3861_1_140

@[reducible] noncomputable def _root_.ec65329_3861_1_169 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_131

@[reducible] noncomputable def _root_.ec65329_3861_1_170 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_132

@[reducible] noncomputable def _root_.ec65329_3861_1_171 :
    Nat :=
  ec65329_3861_1_91 ec65329_3861_1_47

@[reducible] noncomputable def _root_.ec65329_3861_1_172 :
    Nat :=
  Nat.mul (nat_lit 16) ec65329_3861_1_162

@[reducible] noncomputable def _root_.ec65329_3861_1_173 :
    Nat :=
  ec65329_3861_1_89 ec65329_3861_1_41

@[reducible] noncomputable def _root_.ec65329_3861_1_174 :
    Nat :=
  ec65329_3861_1_88 ec65329_3861_1_41

@[reducible] noncomputable def _root_.ec65329_3861_1_175 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3861_1_164

@[reducible] noncomputable def _root_.ec65329_3861_1_176 :
    Nat :=
  ec65329_3861_1_90 ec65329_3861_1_47

@[reducible] noncomputable def _root_.ec65329_3861_1_177 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_159

@[reducible] noncomputable def _root_.ec65329_3861_1_178 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3861_1_171

@[reducible] noncomputable def _root_.ec65329_3861_1_179 :
    Nat :=
  Nat.mul (nat_lit 16) ec65329_3861_1_174

@[reducible] noncomputable def _root_.ec65329_3861_1_181 :
    Nat :=
  Nat.add ec65329_3861_1_66 ec65329_3861_1_75

@[reducible] noncomputable def _root_.ec65329_3861_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec65329_3861_1_9 ec65329_3861_1_14 ec65329_3861_1_100

@[reducible] noncomputable def _root_.ec65329_3861_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec65329_3861_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec65329_3861_1_10 ec65329_3861_1_13 ec65329_3861_1_101

@[reducible] noncomputable def _root_.ec65329_3861_1_184 :
    Nat :=
  Nat.add ec65329_3861_1_77 ec65329_3861_1_118

@[reducible] noncomputable def _root_.ec65329_3861_1_185 :
    Nat :=
  Nat.add ec65329_3861_1_76 ec65329_3861_1_96

@[reducible] noncomputable def _root_.ec65329_3861_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec65329_3861_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec65329_3861_1_2 ec65329_3861_1_61 ec65329_3861_1_98

@[reducible] noncomputable def _root_.ec65329_3861_1_190 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec65329_3861_1_184

@[reducible] noncomputable def _root_.ec65329_3861_1_191 :
    Nat :=
  Nat.add ec65329_3861_1_122 ec65329_3861_1_151

@[reducible] noncomputable def _root_.ec65329_3861_1_192 :
    Nat :=
  Nat.add ec65329_3861_1_141 ec65329_3861_1_123

@[reducible] noncomputable def _root_.ec65329_3861_1_193 :
    Nat :=
  Nat.add ec65329_3861_1_105 ec65329_3861_1_146

@[reducible] noncomputable def _root_.ec65329_3861_1_194 :
    Nat :=
  Nat.add ec65329_3861_1_121 ec65329_3861_1_158

@[reducible] noncomputable def _root_.ec65329_3861_1_195 :
    Nat :=
  Nat.add ec65329_3861_1_166 ec65329_3861_1_92

@[reducible] noncomputable def _root_.ec65329_3861_1_196 :
    Nat :=
  Nat.add ec65329_3861_1_127 ec65329_3861_1_161

@[reducible] noncomputable def _root_.ec65329_3861_1_197 :
    Nat :=
  Nat.add ec65329_3861_1_106 ec65329_3861_1_160

@[reducible] noncomputable def _root_.ec65329_3861_1_198 :
    Nat :=
  Nat.add ec65329_3861_1_168 ec65329_3861_1_116

@[reducible] noncomputable def _root_.ec65329_3861_1_199 :
    Nat :=
  Nat.add ec65329_3861_1_135 ec65329_3861_1_150

@[reducible] noncomputable def _root_.ec65329_3861_1_200 :
    Nat :=
  ec65329_3861_1_6 ec65329_3861_1_192

@[reducible] noncomputable def _root_.ec65329_3861_1_201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec65329_3861_1_191

@[reducible] noncomputable def _root_.ec65329_3861_1_202 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_193

@[reducible] noncomputable def _root_.ec65329_3861_1_203 :
    Nat :=
  Nat.add ec65329_3861_1_173 ec65329_3861_1_110

@[reducible] noncomputable def _root_.ec65329_3861_1_204 :
    Nat :=
  Nat.add ec65329_3861_1_149 ec65329_3861_1_163

@[reducible] noncomputable def _root_.ec65329_3861_1_205 :
    Nat :=
  ec65329_3861_1_0 ec65329_3861_1_195

@[reducible] noncomputable def _root_.ec65329_3861_1_206 :
    Nat :=
  ec65329_3861_1_0 ec65329_3861_1_194

@[reducible] noncomputable def _root_.ec65329_3861_1_207 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec65329_3861_1_197

@[reducible] noncomputable def _root_.ec65329_3861_1_208 :
    Nat :=
  ec65329_3861_1_6 ec65329_3861_1_199

@[reducible] noncomputable def _root_.ec65329_3861_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec65329_3861_1_19 ec65329_3861_1_15 ec65329_3861_1_182

@[reducible] noncomputable def _root_.ec65329_3861_1_210 :
    Nat :=
  Nat.add ec65329_3861_1_152 ec65329_3861_1_172

@[reducible] noncomputable def _root_.ec65329_3861_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec65329_3861_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec65329_3861_1_28 ec65329_3861_1_16 ec65329_3861_1_183

@[reducible] noncomputable def _root_.ec65329_3861_1_212 :
    Nat :=
  Nat.add ec65329_3861_1_165 ec65329_3861_1_173

@[reducible] noncomputable def _root_.ec65329_3861_1_213 :
    Nat :=
  Nat.add ec65329_3861_1_145 ec65329_3861_1_178

@[reducible] noncomputable def _root_.ec65329_3861_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3861_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec65329_3861_1_1 ec65329_3861_1_180 ec65329_3861_1_120

@[reducible] noncomputable def _root_.ec65329_3861_1_215 :
    Nat :=
  Nat.add ec65329_3861_1_175 ec65329_3861_1_176

@[reducible] noncomputable def _root_.ec65329_3861_1_216 :
    Nat :=
  Nat.add ec65329_3861_1_167 ec65329_3861_1_179

@[reducible] noncomputable def _root_.ec65329_3861_1_217 :
    Nat :=
  Nat.add ec65329_3861_1_185 ec65329_3861_1_137

@[reducible] noncomputable def _root_.ec65329_3861_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec65329_3861_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec65329_3861_1_12 ec65329_3861_1_187 ec65329_3861_1_97

@[reducible] noncomputable def _root_.ec65329_3861_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_4) :=
  ec65329_3861_1_27 ec65329_3861_1_186 ec65329_3861_1_113

@[reducible] noncomputable def _root_.ec65329_3861_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211

@[reducible] noncomputable def _root_.ec65329_3861_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3861_1_20 ec65329_3861_1_214

@[reducible] noncomputable def _root_.ec65329_3861_1_232 :
    Nat :=
  Nat.add ec65329_3861_1_157 ec65329_3861_1_202

@[reducible] noncomputable def _root_.ec65329_3861_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec65329_3861_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec65329_3861_1_47 ec65329_3861_1_13 ec65329_3861_1_209

@[reducible] noncomputable def _root_.ec65329_3861_1_234 :
    Nat :=
  Nat.add ec65329_3861_1_198 ec65329_3861_1_169

@[reducible] noncomputable def _root_.ec65329_3861_1_235 :
    Nat :=
  Nat.add ec65329_3861_1_203 ec65329_3861_1_162

@[reducible] noncomputable def _root_.ec65329_3861_1_236 :
    Nat :=
  Nat.add ec65329_3861_1_212 ec65329_3861_1_147

@[reducible] noncomputable def _root_.ec65329_3861_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) ec65329_3861_1_21) :=
  ec65329_3861_1_46 ec65329_3861_1_14 ec65329_3861_1_219

@[reducible] noncomputable def _root_.ec65329_3861_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec65329_3861_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec65329_3861_1_24 ec65329_3861_1_16 ec65329_3861_1_218

@[reducible] noncomputable def _root_.ec65329_3861_1_239 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_235

@[reducible] noncomputable def _root_.ec65329_3861_1_240 :
    Nat :=
  Nat.add ec65329_3861_1_154 ec65329_3861_1_217

@[reducible] noncomputable def _root_.ec65329_3861_1_241 :
    Nat :=
  Nat.add ec65329_3861_1_215 ec65329_3861_1_136

@[reducible] noncomputable def _root_.ec65329_3861_1_242 :
    Nat :=
  ec65329_3861_1_5 ec65329_3861_1_236

@[reducible] noncomputable def _root_.ec65329_3861_1_243 :
    Nat :=
  ec65329_3861_1_6 ec65329_3861_1_241

@[reducible] noncomputable def _root_.ec65329_3861_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233

@[reducible] noncomputable def _root_.ec65329_3861_1_253 :
    Nat :=
  Nat.add ec65329_3861_1_196 ec65329_3861_1_200

@[reducible] noncomputable def _root_.ec65329_3861_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238

@[reducible] noncomputable def _root_.ec65329_3861_1_263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec65329_3861_1_68 ec65329_3861_1_237

@[reducible] noncomputable def _root_.ec65329_3861_1_271 :
    Nat :=
  Nat.add ec65329_3861_1_170 ec65329_3861_1_239

@[reducible] noncomputable def _root_.ec65329_3861_1_272 :
    Nat :=
  Nat.add ec65329_3861_1_177 ec65329_3861_1_242

@[reducible] noncomputable def _root_.ec65329_3861_1_273 :
    Nat :=
  Nat.add ec65329_3861_1_213 ec65329_3861_1_243

@[reducible] noncomputable def _root_.ec65329_3962_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22052) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) ec65329_3962_1_29

@[reducible] noncomputable def _root_.ec65329_3962_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_24

@[reducible] noncomputable def _root_.ec65329_3962_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_21

@[reducible] noncomputable def _root_.ec65329_3962_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_33 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22052) ec65329_3962_1_19

@[reducible] noncomputable def _root_.ec65329_3962_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_11

@[reducible] noncomputable def _root_.ec65329_3962_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3962_1_6

@[reducible] noncomputable def _root_.ec65329_3962_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_35

@[reducible] noncomputable def _root_.ec65329_3962_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3962_1_16

@[reducible] noncomputable def _root_.ec65329_3962_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec65329_3962_1_0

@[reducible] noncomputable def _root_.ec65329_3962_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_2

@[reducible] noncomputable def _root_.ec65329_3962_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_3962_1_3

@[reducible] noncomputable def _root_.ec65329_3962_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_1

@[reducible] noncomputable def _root_.ec65329_3962_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_10

@[reducible] noncomputable def _root_.ec65329_3962_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_3962_1_15

@[reducible] noncomputable def _root_.ec65329_3962_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_3962_1_9

@[reducible] noncomputable def _root_.ec65329_3962_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec65329_3962_1_31

@[reducible] noncomputable def _root_.ec65329_3962_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_3962_1_25

@[reducible] noncomputable def _root_.ec65329_3962_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) ec65329_3962_1_7

@[reducible] noncomputable def _root_.ec65329_3962_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) ec65329_3962_1_2

@[reducible] noncomputable def _root_.ec65329_3962_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec65329_3962_1_32

@[reducible] noncomputable def _root_.ec65329_3962_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) ec65329_3962_1_24

@[reducible] noncomputable def _root_.ec65329_3962_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_47

@[reducible] noncomputable def _root_.ec65329_3962_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_66

@[reducible] noncomputable def _root_.ec65329_3962_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_49

@[reducible] noncomputable def _root_.ec65329_3962_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_53

@[reducible] noncomputable def _root_.ec65329_3962_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_49

@[reducible] noncomputable def _root_.ec65329_3962_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_47

@[reducible] noncomputable def _root_.ec65329_3962_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_66

@[reducible] noncomputable def _root_.ec65329_3962_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_61

@[reducible] noncomputable def _root_.ec65329_3962_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_61

@[reducible] noncomputable def _root_.ec65329_3962_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_53

@[reducible] noncomputable def _root_.ec65329_3962_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_48

@[reducible] noncomputable def _root_.ec65329_3962_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) ec65329_3962_1_54

@[reducible] noncomputable def _root_.ec65329_3962_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) ec65329_3962_1_41

@[reducible] noncomputable def _root_.ec65329_3962_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_44

@[reducible] noncomputable def _root_.ec65329_3962_1_92 :
    Nat :=
  ec65329_3962_1_86 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_56

@[reducible] noncomputable def _root_.ec65329_3962_1_94 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) ec65329_3962_1_43

@[reducible] noncomputable def _root_.ec65329_3962_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) ec65329_3962_1_63

@[reducible] noncomputable def _root_.ec65329_3962_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_3962_1_52

@[reducible] noncomputable def _root_.ec65329_3962_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_3962_1_55

@[reducible] noncomputable def _root_.ec65329_3962_1_98 :
    Nat :=
  ec65329_3962_1_80 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_3962_1_60

@[reducible] noncomputable def _root_.ec65329_3962_1_100 :
    Nat :=
  ec65329_3962_1_75 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_101 :
    Nat :=
  ec65329_3962_1_78 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_102 :
    Nat :=
  ec65329_3962_1_72 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_103 :
    Nat :=
  ec65329_3962_1_71 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_54

@[reducible] noncomputable def _root_.ec65329_3962_1_106 :
    Nat :=
  ec65329_3962_1_84 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_43

@[reducible] noncomputable def _root_.ec65329_3962_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_57

@[reducible] noncomputable def _root_.ec65329_3962_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_50

@[reducible] noncomputable def _root_.ec65329_3962_1_110 :
    Nat :=
  ec65329_3962_1_81 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_3962_1_59

@[reducible] noncomputable def _root_.ec65329_3962_1_112 :
    Nat :=
  ec65329_3962_1_74 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_3962_1_62

@[reducible] noncomputable def _root_.ec65329_3962_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_90

@[reducible] noncomputable def _root_.ec65329_3962_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_107

@[reducible] noncomputable def _root_.ec65329_3962_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_96

@[reducible] noncomputable def _root_.ec65329_3962_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_113

@[reducible] noncomputable def _root_.ec65329_3962_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_107

@[reducible] noncomputable def _root_.ec65329_3962_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_111

@[reducible] noncomputable def _root_.ec65329_3962_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_96

@[reducible] noncomputable def _root_.ec65329_3962_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_90

@[reducible] noncomputable def _root_.ec65329_3962_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_113

@[reducible] noncomputable def _root_.ec65329_3962_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_99

@[reducible] noncomputable def _root_.ec65329_3962_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_99

@[reducible] noncomputable def _root_.ec65329_3962_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_111

@[reducible] noncomputable def _root_.ec65329_3962_1_142 :
    Nat :=
  ec65329_3962_1_81 ec65329_3962_1_32

@[reducible] noncomputable def _root_.ec65329_3962_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_88

@[reducible] noncomputable def _root_.ec65329_3962_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_108

@[reducible] noncomputable def _root_.ec65329_3962_1_146 :
    Nat :=
  ec65329_3962_1_71 ec65329_3962_1_19

@[reducible] noncomputable def _root_.ec65329_3962_1_147 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_103

@[reducible] noncomputable def _root_.ec65329_3962_1_148 :
    Nat :=
  ec65329_3962_1_123 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_101

@[reducible] noncomputable def _root_.ec65329_3962_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6740) ec65329_3962_1_107

@[reducible] noncomputable def _root_.ec65329_3962_1_151 :
    Nat :=
  ec65329_3962_1_125 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_152 :
    Nat :=
  ec65329_3962_1_84 ec65329_3962_1_31

@[reducible] noncomputable def _root_.ec65329_3962_1_154 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_112

@[reducible] noncomputable def _root_.ec65329_3962_1_155 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_92

@[reducible] noncomputable def _root_.ec65329_3962_1_156 :
    Nat :=
  ec65329_3962_1_72 ec65329_3962_1_32

@[reducible] noncomputable def _root_.ec65329_3962_1_157 :
    Nat :=
  ec65329_3962_1_130 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_159 :
    Nat :=
  ec65329_3962_1_85 ec65329_3962_1_31

@[reducible] noncomputable def _root_.ec65329_3962_1_161 :
    Nat :=
  ec65329_3962_1_132 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_93

@[reducible] noncomputable def _root_.ec65329_3962_1_163 :
    Nat :=
  ec65329_3962_1_75 ec65329_3962_1_0

@[reducible] noncomputable def _root_.ec65329_3962_1_164 :
    Nat :=
  ec65329_3962_1_124 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_165 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_100

@[reducible] noncomputable def _root_.ec65329_3962_1_166 :
    Nat :=
  ec65329_3962_1_121 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) ec65329_3962_1_95

@[reducible] noncomputable def _root_.ec65329_3962_1_168 :
    Nat :=
  Nat.mul (nat_lit 70) ec65329_3962_1_110

@[reducible] noncomputable def _root_.ec65329_3962_1_169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) ec65329_3962_1_104

@[reducible] noncomputable def _root_.ec65329_3962_1_170 :
    Nat :=
  ec65329_3962_1_140 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_171 :
    Nat :=
  ec65329_3962_1_78 ec65329_3962_1_6

@[reducible] noncomputable def _root_.ec65329_3962_1_172 :
    Nat :=
  ec65329_3962_1_122 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_173 :
    Nat :=
  ec65329_3962_1_126 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_174 :
    Nat :=
  Nat.mul (nat_lit 5193) ec65329_3962_1_98

@[reducible] noncomputable def _root_.ec65329_3962_1_175 :
    Nat :=
  ec65329_3962_1_134 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_3962_1_97

@[reducible] noncomputable def _root_.ec65329_3962_1_177 :
    Nat :=
  ec65329_3962_1_137 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_178 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_106

@[reducible] noncomputable def _root_.ec65329_3962_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec65329_3962_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def _root_.ec65329_3962_1_180 :
    Nat :=
  ec65329_3962_1_115 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_3962_1_104

@[reducible] noncomputable def _root_.ec65329_3962_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_91

@[reducible] noncomputable def _root_.ec65329_3962_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_109

@[reducible] noncomputable def _root_.ec65329_3962_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_184

@[reducible] noncomputable def _root_.ec65329_3962_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_176

@[reducible] noncomputable def _root_.ec65329_3962_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_184

@[reducible] noncomputable def _root_.ec65329_3962_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_167

@[reducible] noncomputable def _root_.ec65329_3962_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_181

@[reducible] noncomputable def _root_.ec65329_3962_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_181

@[reducible] noncomputable def _root_.ec65329_3962_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_176

@[reducible] noncomputable def _root_.ec65329_3962_1_193 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_167

@[reducible] noncomputable def _root_.ec65329_3962_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1679308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1679308))

@[reducible] noncomputable def _root_.ec65329_3962_1_195 :
    Nat :=
  ec65329_3962_1_190 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_196 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_152

@[reducible] noncomputable def _root_.ec65329_3962_1_197 :
    Nat :=
  ec65329_3962_1_123 ec65329_3962_1_25

@[reducible] noncomputable def _root_.ec65329_3962_1_198 :
    Nat :=
  ec65329_3962_1_189 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28147109278208000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28147109278208000))

@[reducible] noncomputable def _root_.ec65329_3962_1_201 :
    Nat :=
  ec65329_3962_1_186 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_162

@[reducible] noncomputable def _root_.ec65329_3962_1_204 :
    Nat :=
  ec65329_3962_1_134 ec65329_3962_1_9

@[reducible] noncomputable def _root_.ec65329_3962_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def _root_.ec65329_3962_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_182

@[reducible] noncomputable def _root_.ec65329_3962_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def _root_.ec65329_3962_1_208 :
    Nat :=
  ec65329_3962_1_137 ec65329_3962_1_9

@[reducible] noncomputable def _root_.ec65329_3962_1_209 :
    Nat :=
  ec65329_3962_1_185 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_211 :
    Nat :=
  Nat.mul (nat_lit 320) ec65329_3962_1_146

@[reducible] noncomputable def _root_.ec65329_3962_1_212 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_180

@[reducible] noncomputable def _root_.ec65329_3962_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888))

@[reducible] noncomputable def _root_.ec65329_3962_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600))

@[reducible] noncomputable def _root_.ec65329_3962_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_145

@[reducible] noncomputable def _root_.ec65329_3962_1_217 :
    Nat :=
  ec65329_3962_1_126 ec65329_3962_1_16

@[reducible] noncomputable def _root_.ec65329_3962_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_143

@[reducible] noncomputable def _root_.ec65329_3962_1_219 :
    Nat :=
  ec65329_3962_1_125 ec65329_3962_1_15

@[reducible] noncomputable def _root_.ec65329_3962_1_220 :
    Nat :=
  ec65329_3962_1_130 ec65329_3962_1_29

@[reducible] noncomputable def _root_.ec65329_3962_1_221 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_156

@[reducible] noncomputable def _root_.ec65329_3962_1_222 :
    Nat :=
  ec65329_3962_1_187 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_223 :
    Nat :=
  Nat.mul (nat_lit 20493) ec65329_3962_1_175

@[reducible] noncomputable def _root_.ec65329_3962_1_224 :
    Nat :=
  ec65329_3962_1_124 ec65329_3962_1_24

@[reducible] noncomputable def _root_.ec65329_3962_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def _root_.ec65329_3962_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000))

@[reducible] noncomputable def _root_.ec65329_3962_1_227 :
    Nat :=
  ec65329_3962_1_115 ec65329_3962_1_29

@[reducible] noncomputable def _root_.ec65329_3962_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec65329_3962_1_229 :
    Nat :=
  ec65329_3962_1_132 ec65329_3962_1_25

@[reducible] noncomputable def _root_.ec65329_3962_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22052) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22052))

@[reducible] noncomputable def _root_.ec65329_3962_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460))

@[reducible] noncomputable def _root_.ec65329_3962_1_232 :
    Nat :=
  Nat.add ec65329_3962_1_173 (nat_lit 0)

@[reducible] noncomputable def _root_.ec65329_3962_1_233 :
    Nat :=
  ec65329_3962_1_122 ec65329_3962_1_16

@[reducible] noncomputable def _root_.ec65329_3962_1_234 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_166

@[reducible] noncomputable def _root_.ec65329_3962_1_235 :
    Nat :=
  ec65329_3962_1_188 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def _root_.ec65329_3962_1_238 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_151

@[reducible] noncomputable def _root_.ec65329_3962_1_240 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_173

@[reducible] noncomputable def _root_.ec65329_3962_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec65329_3962_1_242 :
    Nat :=
  ec65329_3962_1_140 ec65329_3962_1_15

@[reducible] noncomputable def _root_.ec65329_3962_1_243 :
    Nat :=
  ec65329_3962_1_193 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_244 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_164

@[reducible] noncomputable def _root_.ec65329_3962_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5460) ec65329_3962_1_181

@[reducible] noncomputable def _root_.ec65329_3962_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 528068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 528068))

@[reducible] noncomputable def _root_.ec65329_3962_1_247 :
    Nat :=
  ec65329_3962_1_192 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_248 :
    Nat :=
  ec65329_3962_1_121 ec65329_3962_1_24

@[reducible] noncomputable def _root_.ec65329_3962_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59720) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59720))

@[reducible] noncomputable def _root_.ec65329_3962_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219895996778496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219895996778496))

@[reducible] noncomputable def _root_.ec65329_3962_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740))

@[reducible] noncomputable def _root_.ec65329_3962_1_254 :
    Nat :=
  ec65329_3962_1_28 ec65329_3962_1_165

@[reducible] noncomputable def _root_.ec65329_3962_1_256 :
    Nat :=
  ec65329_3962_1_4 ec65329_3962_1_149

@[reducible] noncomputable def _root_.ec65329_3962_1_257 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5192)) ec65329_3962_1_147

@[reducible] noncomputable def _root_.ec65329_3962_1_259 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_242

@[reducible] noncomputable def _root_.ec65329_3962_1_260 :
    Nat :=
  ec65329_3962_1_192 ec65329_3962_1_3

@[reducible] noncomputable def _root_.ec65329_3962_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_206

@[reducible] noncomputable def _root_.ec65329_3962_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_203

@[reducible] noncomputable def _root_.ec65329_3962_1_263 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_235

@[reducible] noncomputable def _root_.ec65329_3962_1_264 :
    Nat :=
  ec65329_3962_1_124 ec65329_3962_1_43

@[reducible] noncomputable def _root_.ec65329_3962_1_265 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3962_1_219

@[reducible] noncomputable def _root_.ec65329_3962_1_266 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_247

@[reducible] noncomputable def _root_.ec65329_3962_1_267 :
    Nat :=
  Nat.mul (nat_lit 7) ec65329_3962_1_201

@[reducible] noncomputable def _root_.ec65329_3962_1_268 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_227

@[reducible] noncomputable def _root_.ec65329_3962_1_269 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_224

@[reducible] noncomputable def _root_.ec65329_3962_1_270 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_198

@[reducible] noncomputable def _root_.ec65329_3962_1_271 :
    Nat :=
  ec65329_3962_1_126 ec65329_3962_1_52

@[reducible] noncomputable def _root_.ec65329_3962_1_272 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_209

@[reducible] noncomputable def _root_.ec65329_3962_1_273 :
    Nat :=
  ec65329_3962_1_190 ec65329_3962_1_2

@[reducible] noncomputable def _root_.ec65329_3962_1_274 :
    Nat :=
  ec65329_3962_1_189 ec65329_3962_1_2

@[reducible] noncomputable def _root_.ec65329_3962_1_275 :
    Nat :=
  ec65329_3962_1_186 ec65329_3962_1_3

@[reducible] noncomputable def _root_.ec65329_3962_1_276 :
    Nat :=
  ec65329_3962_1_123 ec65329_3962_1_62

@[reducible] noncomputable def _root_.ec65329_3962_1_277 :
    Nat :=
  ec65329_3962_1_121 ec65329_3962_1_43

@[reducible] noncomputable def _root_.ec65329_3962_1_278 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_3962_1_195

@[reducible] noncomputable def _root_.ec65329_3962_1_279 :
    Nat :=
  ec65329_3962_1_134 ec65329_3962_1_60

@[reducible] noncomputable def _root_.ec65329_3962_1_280 :
    Nat :=
  ec65329_3962_1_185 ec65329_3962_1_35

@[reducible] noncomputable def _root_.ec65329_3962_1_281 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_197

@[reducible] noncomputable def _root_.ec65329_3962_1_282 :
    Nat :=
  ec65329_3962_1_130 ec65329_3962_1_41

@[reducible] noncomputable def _root_.ec65329_3962_1_283 :
    Nat :=
  Nat.mul (nat_lit 20493) ec65329_3962_1_209

@[reducible] noncomputable def _root_.ec65329_3962_1_284 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_220

@[reducible] noncomputable def _root_.ec65329_3962_1_285 :
    Nat :=
  ec65329_3962_1_187 ec65329_3962_1_35

@[reducible] noncomputable def _root_.ec65329_3962_1_286 :
    Nat :=
  ec65329_3962_1_122 ec65329_3962_1_52

@[reducible] noncomputable def _root_.ec65329_3962_1_287 :
    Nat :=
  ec65329_3962_1_188 ec65329_3962_1_7

@[reducible] noncomputable def _root_.ec65329_3962_1_288 :
    Nat :=
  ec65329_3962_1_125 ec65329_3962_1_59

@[reducible] noncomputable def _root_.ec65329_3962_1_289 :
    Nat :=
  Nat.mul (nat_lit 7) ec65329_3962_1_243

@[reducible] noncomputable def _root_.ec65329_3962_1_290 :
    Nat :=
  ec65329_3962_1_132 ec65329_3962_1_62

@[reducible] noncomputable def _root_.ec65329_3962_1_291 :
    Nat :=
  ec65329_3962_1_115 ec65329_3962_1_41

@[reducible] noncomputable def _root_.ec65329_3962_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_216

@[reducible] noncomputable def _root_.ec65329_3962_1_293 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_201

@[reducible] noncomputable def _root_.ec65329_3962_1_294 :
    Nat :=
  ec65329_3962_1_140 ec65329_3962_1_59

@[reducible] noncomputable def _root_.ec65329_3962_1_295 :
    Nat :=
  ec65329_3962_1_193 ec65329_3962_1_7

@[reducible] noncomputable def _root_.ec65329_3962_1_296 :
    Nat :=
  ec65329_3962_1_137 ec65329_3962_1_60

@[reducible] noncomputable def _root_.ec65329_3962_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_218

@[reducible] noncomputable def _root_.ec65329_3962_1_298 :
    Nat → Nat :=
  Nat.add ec65329_3962_1_278

@[reducible] noncomputable def _root_.ec65329_3962_1_299 :
    Nat :=
  ec65329_3962_1_187 ec65329_3962_1_50

@[reducible] noncomputable def _root_.ec65329_3962_1_300 :
    Nat :=
  ec65329_3962_1_190 ec65329_3962_1_54

@[reducible] noncomputable def _root_.ec65329_3962_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_297

@[reducible] noncomputable def _root_.ec65329_3962_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_292

@[reducible] noncomputable def _root_.ec65329_3962_1_303 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_271

@[reducible] noncomputable def _root_.ec65329_3962_1_304 :
    Nat :=
  ec65329_3962_1_186 ec65329_3962_1_55

@[reducible] noncomputable def _root_.ec65329_3962_1_305 :
    Nat :=
  Nat.mul (nat_lit 10) ec65329_3962_1_287

@[reducible] noncomputable def _root_.ec65329_3962_1_306 :
    Nat :=
  Nat.mul (nat_lit 12800) ec65329_3962_1_296

@[reducible] noncomputable def _root_.ec65329_3962_1_307 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_290

@[reducible] noncomputable def _root_.ec65329_3962_1_308 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_277

@[reducible] noncomputable def _root_.ec65329_3962_1_309 :
    Nat :=
  ec65329_3962_1_185 ec65329_3962_1_50

@[reducible] noncomputable def _root_.ec65329_3962_1_310 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_285

@[reducible] noncomputable def _root_.ec65329_3962_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_262

@[reducible] noncomputable def _root_.ec65329_3962_1_312 :
    Nat :=
  Nat.mul (nat_lit 3) ec65329_3962_1_295

@[reducible] noncomputable def _root_.ec65329_3962_1_313 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_273

@[reducible] noncomputable def _root_.ec65329_3962_1_314 :
    Nat :=
  ec65329_3962_1_189 ec65329_3962_1_54

@[reducible] noncomputable def _root_.ec65329_3962_1_315 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_279

@[reducible] noncomputable def _root_.ec65329_3962_1_316 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_294

@[reducible] noncomputable def _root_.ec65329_3962_1_317 :
    Nat :=
  ec65329_3962_1_188 ec65329_3962_1_63

@[reducible] noncomputable def _root_.ec65329_3962_1_318 :
    Nat :=
  ec65329_3962_1_192 ec65329_3962_1_55

@[reducible] noncomputable def _root_.ec65329_3962_1_319 :
    Nat :=
  Nat.add ec65329_3962_1_260 (nat_lit 0)

@[reducible] noncomputable def _root_.ec65329_3962_1_320 :
    Nat :=
  ec65329_3962_1_193 ec65329_3962_1_63

@[reducible] noncomputable def _root_.ec65329_3962_1_321 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_280

@[reducible] noncomputable def _root_.ec65329_3962_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_261

@[reducible] noncomputable def _root_.ec65329_3962_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81)) ec65329_3962_1_293

@[reducible] noncomputable def _root_.ec65329_3962_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236

@[reducible] noncomputable def _root_.ec65329_3962_1_326 :
    Nat :=
  ec65329_3962_1_189 ec65329_3962_1_104

@[reducible] noncomputable def _root_.ec65329_3962_1_327 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_314

@[reducible] noncomputable def _root_.ec65329_3962_1_328 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_320

@[reducible] noncomputable def _root_.ec65329_3962_1_329 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_314

@[reducible] noncomputable def _root_.ec65329_3962_1_330 :
    Nat :=
  Nat.mul (nat_lit 10) ec65329_3962_1_318

@[reducible] noncomputable def _root_.ec65329_3962_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_311

@[reducible] noncomputable def _root_.ec65329_3962_1_332 :
    Nat :=
  ec65329_3962_1_190 ec65329_3962_1_104

@[reducible] noncomputable def _root_.ec65329_3962_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_322

@[reducible] noncomputable def _root_.ec65329_3962_1_334 :
    Nat :=
  ec65329_3962_1_188 ec65329_3962_1_95

@[reducible] noncomputable def _root_.ec65329_3962_1_335 :
    Nat :=
  Nat.mul (nat_lit 26) ec65329_3962_1_304

@[reducible] noncomputable def _root_.ec65329_3962_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_301

@[reducible] noncomputable def _root_.ec65329_3962_1_338 :
    Nat :=
  ec65329_3962_1_193 ec65329_3962_1_95

@[reducible] noncomputable def _root_.ec65329_3962_1_339 :
    Nat :=
  ec65329_3962_1_187 ec65329_3962_1_109

@[reducible] noncomputable def _root_.ec65329_3962_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_302

@[reducible] noncomputable def _root_.ec65329_3962_1_341 :
    Nat :=
  ec65329_3962_1_185 ec65329_3962_1_109

@[reducible] noncomputable def _root_.ec65329_3962_1_342 :
    Nat :=
  ec65329_3962_1_186 ec65329_3962_1_97

@[reducible] noncomputable def _root_.ec65329_3962_1_343 :
    Nat :=
  ec65329_3962_1_20 ec65329_3962_1_319

@[reducible] noncomputable def _root_.ec65329_3962_1_345 :
    Nat :=
  Nat.mul (nat_lit 6400) ec65329_3962_1_339

@[reducible] noncomputable def _root_.ec65329_3962_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_340

@[reducible] noncomputable def _root_.ec65329_3962_1_347 :
    Nat :=
  Nat.add ec65329_3962_1_159 ec65329_3962_1_178

@[reducible] noncomputable def _root_.ec65329_3962_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_336

@[reducible] noncomputable def _root_.ec65329_3962_1_349 :
    Nat :=
  Nat.add ec65329_3962_1_154 ec65329_3962_1_171

@[reducible] noncomputable def _root_.ec65329_3962_1_351 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_342

@[reducible] noncomputable def _root_.ec65329_3962_1_352 :
    Nat :=
  Nat.add ec65329_3962_1_155 ec65329_3962_1_163

@[reducible] noncomputable def _root_.ec65329_3962_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_333

@[reducible] noncomputable def _root_.ec65329_3962_1_354 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_326

@[reducible] noncomputable def _root_.ec65329_3962_1_355 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_3962_1_326

@[reducible] noncomputable def _root_.ec65329_3962_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_331

@[reducible] noncomputable def _root_.ec65329_3962_1_357 :
    Nat :=
  ec65329_3962_1_28 ec65329_3962_1_329

@[reducible] noncomputable def _root_.ec65329_3962_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_3962_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec65329_3962_1_25 ec65329_3962_1_73 ec65329_3962_1_179

@[reducible] noncomputable def _root_.ec65329_3962_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_3962_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec65329_3962_1_9 ec65329_3962_1_36 ec65329_3962_1_225

@[reducible] noncomputable def _root_.ec65329_3962_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_3962_1_35 ec65329_3962_1_39 ec65329_3962_1_226

@[reducible] noncomputable def _root_.ec65329_3962_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_348

@[reducible] noncomputable def _root_.ec65329_3962_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_346

@[reducible] noncomputable def _root_.ec65329_3962_1_364 :
    Nat :=
  Nat.add ec65329_3962_1_174 ec65329_3962_1_211

@[reducible] noncomputable def _root_.ec65329_3962_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_353

@[reducible] noncomputable def _root_.ec65329_3962_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_356

@[reducible] noncomputable def _root_.ec65329_3962_1_368 :
    Nat :=
  ec65329_3962_1_28 ec65329_3962_1_354

@[reducible] noncomputable def _root_.ec65329_3962_1_369 :
    Nat :=
  Nat.add ec65329_3962_1_172 ec65329_3962_1_286

@[reducible] noncomputable def _root_.ec65329_3962_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_366

@[reducible] noncomputable def _root_.ec65329_3962_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_367

@[reducible] noncomputable def _root_.ec65329_3962_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_361

@[reducible] noncomputable def _root_.ec65329_3962_1_378 :
    Nat :=
  Nat.add ec65329_3962_1_276 ec65329_3962_1_161

@[reducible] noncomputable def _root_.ec65329_3962_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_363

@[reducible] noncomputable def _root_.ec65329_3962_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219895996778496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_11 ec65329_3962_1_129 ec65329_3962_1_250

@[reducible] noncomputable def _root_.ec65329_3962_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 528068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_21 ec65329_3962_1_129 ec65329_3962_1_246

@[reducible] noncomputable def _root_.ec65329_3962_1_384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_3962_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_3962_1_3 ec65329_3962_1_129 ec65329_3962_1_214

@[reducible] noncomputable def _root_.ec65329_3962_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28147109278208000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_10 ec65329_3962_1_129 ec65329_3962_1_199

@[reducible] noncomputable def _root_.ec65329_3962_1_386 :
    Nat :=
  Nat.add ec65329_3962_1_264 ec65329_3962_1_248

@[reducible] noncomputable def _root_.ec65329_3962_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_375

@[reducible] noncomputable def _root_.ec65329_3962_1_388 :
    Nat :=
  Nat.add ec65329_3962_1_238 ec65329_3962_1_259

@[reducible] noncomputable def _root_.ec65329_3962_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_379

@[reducible] noncomputable def _root_.ec65329_3962_1_390 :
    Nat :=
  Nat.add ec65329_3962_1_212 ec65329_3962_1_284

@[reducible] noncomputable def _root_.ec65329_3962_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_372

@[reducible] noncomputable def _root_.ec65329_3962_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_374

@[reducible] noncomputable def _root_.ec65329_3962_1_393 :
    Nat :=
  ec65329_3962_1_4 ec65329_3962_1_378

@[reducible] noncomputable def _root_.ec65329_3962_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_391

@[reducible] noncomputable def _root_.ec65329_3962_1_396 :
    Nat :=
  Nat.add ec65329_3962_1_268 ec65329_3962_1_282

@[reducible] noncomputable def _root_.ec65329_3962_1_397 :
    Nat :=
  Nat.add ec65329_3962_1_223 ec65329_3962_1_306

@[reducible] noncomputable def _root_.ec65329_3962_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_389

@[reducible] noncomputable def _root_.ec65329_3962_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_387

@[reducible] noncomputable def _root_.ec65329_3962_1_400 :
    Nat :=
  Nat.add ec65329_3962_1_244 ec65329_3962_1_308

@[reducible] noncomputable def _root_.ec65329_3962_1_401 :
    Nat :=
  Nat.add ec65329_3962_1_315 ec65329_3962_1_208

@[reducible] noncomputable def _root_.ec65329_3962_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_392

@[reducible] noncomputable def _root_.ec65329_3962_1_403 :
    Nat :=
  ec65329_3962_1_17 ec65329_3962_1_386

@[reducible] noncomputable def _root_.ec65329_3962_1_404 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec65329_3962_1_390

@[reducible] noncomputable def _root_.ec65329_3962_1_405 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec65329_3962_1_388

@[reducible] noncomputable def _root_.ec65329_3962_1_406 :
    Nat :=
  Nat.add ec65329_3962_1_281 ec65329_3962_1_307

@[reducible] noncomputable def _root_.ec65329_3962_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_398

@[reducible] noncomputable def _root_.ec65329_3962_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_399

@[reducible] noncomputable def _root_.ec65329_3962_1_409 :
    Nat :=
  Nat.add ec65329_3962_1_305 ec65329_3962_1_289

@[reducible] noncomputable def _root_.ec65329_3962_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_402

@[reducible] noncomputable def _root_.ec65329_3962_1_411 :
    Nat :=
  Nat.add ec65329_3962_1_272 ec65329_3962_1_310

@[reducible] noncomputable def _root_.ec65329_3962_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_395

@[reducible] noncomputable def _root_.ec65329_3962_1_413 :
    Nat :=
  Nat.add ec65329_3962_1_265 ec65329_3962_1_316

@[reducible] noncomputable def _root_.ec65329_3962_1_414 :
    Nat :=
  ec65329_3962_1_17 ec65329_3962_1_396

@[reducible] noncomputable def _root_.ec65329_3962_1_415 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec65329_3962_1_397

@[reducible] noncomputable def _root_.ec65329_3962_1_416 :
    Nat :=
  ec65329_3962_1_23 ec65329_3962_1_401

@[reducible] noncomputable def _root_.ec65329_3962_1_417 :
    Nat :=
  Nat.add ec65329_3962_1_330 ec65329_3962_1_267

@[reducible] noncomputable def _root_.ec65329_3962_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_3962_1_50 ec65329_3962_1_37 ec65329_3962_1_360

@[reducible] noncomputable def _root_.ec65329_3962_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_3962_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec65329_3962_1_60 ec65329_3962_1_40 ec65329_3962_1_359

@[reducible] noncomputable def _root_.ec65329_3962_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_408

@[reducible] noncomputable def _root_.ec65329_3962_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 528068) ec65329_3962_1_412

@[reducible] noncomputable def _root_.ec65329_3962_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_410

@[reducible] noncomputable def _root_.ec65329_3962_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_407

@[reducible] noncomputable def _root_.ec65329_3962_1_424 :
    Nat :=
  ec65329_3962_1_298 ec65329_3962_1_327

@[reducible] noncomputable def _root_.ec65329_3962_1_425 :
    Nat :=
  Nat.add ec65329_3962_1_263 ec65329_3962_1_328

@[reducible] noncomputable def _root_.ec65329_3962_1_427 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_421

@[reducible] noncomputable def _root_.ec65329_3962_1_428 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_421

@[reducible] noncomputable def _root_.ec65329_3962_1_429 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191)) ec65329_3962_1_409

@[reducible] noncomputable def _root_.ec65329_3962_1_430 :
    Nat :=
  ec65329_3962_1_23 ec65329_3962_1_411

@[reducible] noncomputable def _root_.ec65329_3962_1_431 :
    Nat :=
  ec65329_3962_1_4 ec65329_3962_1_413

@[reducible] noncomputable def _root_.ec65329_3962_1_432 :
    Nat :=
  ec65329_3962_1_428 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_423

@[reducible] noncomputable def _root_.ec65329_3962_1_434 :
    Nat :=
  Nat.add ec65329_3962_1_300 ec65329_3962_1_332

@[reducible] noncomputable def _root_.ec65329_3962_1_435 :
    Nat :=
  ec65329_3962_1_298 ec65329_3962_1_355

@[reducible] noncomputable def _root_.ec65329_3962_1_436 :
    Nat :=
  Nat.add ec65329_3962_1_283 ec65329_3962_1_345

@[reducible] noncomputable def _root_.ec65329_3962_1_437 :
    Nat :=
  Nat.add ec65329_3962_1_332 ec65329_3962_1_300

@[reducible] noncomputable def _root_.ec65329_3962_1_438 :
    Nat :=
  Nat.add ec65329_3962_1_338 ec65329_3962_1_312

@[reducible] noncomputable def _root_.ec65329_3962_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_420

@[reducible] noncomputable def _root_.ec65329_3962_1_440 :
    Nat :=
  Nat.add ec65329_3962_1_266 ec65329_3962_1_351

@[reducible] noncomputable def _root_.ec65329_3962_1_441 :
    Nat :=
  ec65329_3962_1_427 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_422

@[reducible] noncomputable def _root_.ec65329_3962_1_443 :
    Nat :=
  Nat.add ec65329_3962_1_321 ec65329_3962_1_341

@[reducible] noncomputable def _root_.ec65329_3962_1_444 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1663)) ec65329_3962_1_417

@[reducible] noncomputable def _root_.ec65329_3962_1_445 :
    Nat :=
  ec65329_3962_1_8 ec65329_3962_1_425

@[reducible] noncomputable def _root_.ec65329_3962_1_446 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_21

@[reducible] noncomputable def _root_.ec65329_3962_1_447 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_432

@[reducible] noncomputable def _root_.ec65329_3962_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_433

@[reducible] noncomputable def _root_.ec65329_3962_1_449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_3962_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec65329_3962_1_6 ec65329_3962_1_350 ec65329_3962_1_207

@[reducible] noncomputable def _root_.ec65329_3962_1_450 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_441

@[reducible] noncomputable def _root_.ec65329_3962_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_439

@[reducible] noncomputable def _root_.ec65329_3962_1_452 :
    Nat :=
  Nat.add ec65329_3962_1_369 ec65329_3962_1_217

@[reducible] noncomputable def _root_.ec65329_3962_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1679308) ec65329_3962_1_442

@[reducible] noncomputable def _root_.ec65329_3962_1_454 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_21

@[reducible] noncomputable def _root_.ec65329_3962_1_455 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_453

@[reducible] noncomputable def _root_.ec65329_3962_1_456 :
    Nat :=
  ec65329_3962_1_8 ec65329_3962_1_440

@[reducible] noncomputable def _root_.ec65329_3962_1_457 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_453

@[reducible] noncomputable def _root_.ec65329_3962_1_458 :
    Nat :=
  ec65329_3962_1_4 ec65329_3962_1_436

@[reducible] noncomputable def _root_.ec65329_3962_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_448

@[reducible] noncomputable def _root_.ec65329_3962_1_460 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_44

@[reducible] noncomputable def _root_.ec65329_3962_1_461 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_446

@[reducible] noncomputable def _root_.ec65329_3962_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_451

@[reducible] noncomputable def _root_.ec65329_3962_1_463 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_44

@[reducible] noncomputable def _root_.ec65329_3962_1_464 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59720) ec65329_3962_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59720) ec65329_3962_1_7 ec65329_3962_1_362 ec65329_3962_1_249

@[reducible] noncomputable def _root_.ec65329_3962_1_465 :
    Nat :=
  ec65329_3962_1_457 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_3962_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec65329_3962_1_15 ec65329_3962_1_362 ec65329_3962_1_205

@[reducible] noncomputable def _root_.ec65329_3962_1_467 :
    Nat :=
  ec65329_3962_1_455 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_24) :=
  ec65329_3962_1_67 ec65329_3962_1_365 ec65329_3962_1_251

@[reducible] noncomputable def _root_.ec65329_3962_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec65329_3962_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec65329_3962_1_32 ec65329_3962_1_362 ec65329_3962_1_228

@[reducible] noncomputable def _root_.ec65329_3962_1_470 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27116)) ec65329_3962_1_450

@[reducible] noncomputable def _root_.ec65329_3962_1_471 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_91

@[reducible] noncomputable def _root_.ec65329_3962_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_462

@[reducible] noncomputable def _root_.ec65329_3962_1_473 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_465

@[reducible] noncomputable def _root_.ec65329_3962_1_474 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_91

@[reducible] noncomputable def _root_.ec65329_3962_1_475 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_467

@[reducible] noncomputable def _root_.ec65329_3962_1_476 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_463

@[reducible] noncomputable def _root_.ec65329_3962_1_477 :
    Nat :=
  Nat.mul (nat_lit 8) ec65329_3962_1_465

@[reducible] noncomputable def _root_.ec65329_3962_1_478 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_1

@[reducible] noncomputable def _root_.ec65329_3962_1_479 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_1

@[reducible] noncomputable def _root_.ec65329_3962_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_459

@[reducible] noncomputable def _root_.ec65329_3962_1_482 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_461

@[reducible] noncomputable def _root_.ec65329_3962_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419

@[reducible] noncomputable def _root_.ec65329_3962_1_488 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_56

@[reducible] noncomputable def _root_.ec65329_3962_1_489 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_471

@[reducible] noncomputable def _root_.ec65329_3962_1_491 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_56

@[reducible] noncomputable def _root_.ec65329_3962_1_492 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_471

@[reducible] noncomputable def _root_.ec65329_3962_1_494 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_182

@[reducible] noncomputable def _root_.ec65329_3962_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_480

@[reducible] noncomputable def _root_.ec65329_3962_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_472

@[reducible] noncomputable def _root_.ec65329_3962_1_497 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_182

@[reducible] noncomputable def _root_.ec65329_3962_1_498 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3962_1_474

@[reducible] noncomputable def _root_.ec65329_3962_1_500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 61926)) ec65329_3962_1_473

@[reducible] noncomputable def _root_.ec65329_3962_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449

@[reducible] noncomputable def _root_.ec65329_3962_1_504 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_206

@[reducible] noncomputable def _root_.ec65329_3962_1_505 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_488

@[reducible] noncomputable def _root_.ec65329_3962_1_506 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_93

@[reducible] noncomputable def _root_.ec65329_3962_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_495

@[reducible] noncomputable def _root_.ec65329_3962_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_496

@[reducible] noncomputable def _root_.ec65329_3962_1_509 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_93

@[reducible] noncomputable def _root_.ec65329_3962_1_510 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_206

@[reducible] noncomputable def _root_.ec65329_3962_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_3962_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_3962_1_109 ec65329_3962_1_36 ec65329_3962_1_418

@[reducible] noncomputable def _root_.ec65329_3962_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec65329_3962_1_66 ec65329_3962_1_469

@[reducible] noncomputable def _root_.ec65329_3962_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_507

@[reducible] noncomputable def _root_.ec65329_3962_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_508

@[reducible] noncomputable def _root_.ec65329_3962_1_518 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_162

@[reducible] noncomputable def _root_.ec65329_3962_1_521 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_261

@[reducible] noncomputable def _root_.ec65329_3962_1_522 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_261

@[reducible] noncomputable def _root_.ec65329_3962_1_523 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_162

@[reducible] noncomputable def _root_.ec65329_3962_1_524 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_509

@[reducible] noncomputable def _root_.ec65329_3962_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_516

@[reducible] noncomputable def _root_.ec65329_3962_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_517

@[reducible] noncomputable def _root_.ec65329_3962_1_527 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_203

@[reducible] noncomputable def _root_.ec65329_3962_1_528 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_322

@[reducible] noncomputable def _root_.ec65329_3962_1_529 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_203

@[reducible] noncomputable def _root_.ec65329_3962_1_530 :
    Nat :=
  Nat.add ec65329_3962_1_434 ec65329_3962_1_274

@[reducible] noncomputable def _root_.ec65329_3962_1_531 :
    Nat :=
  Nat.add ec65329_3962_1_437 ec65329_3962_1_274

@[reducible] noncomputable def _root_.ec65329_3962_1_532 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_322

@[reducible] noncomputable def _root_.ec65329_3962_1_533 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_523

@[reducible] noncomputable def _root_.ec65329_3962_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_3962_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec65329_3962_1_59 ec65329_3962_1_40 ec65329_3962_1_466

@[reducible] noncomputable def _root_.ec65329_3962_1_535 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_3962_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec65329_3962_1_62 ec65329_3962_1_362 ec65329_3962_1_358

@[reducible] noncomputable def _root_.ec65329_3962_1_536 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_524

@[reducible] noncomputable def _root_.ec65329_3962_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_3962_1_43) :=
  ec65329_3962_1_94 ec65329_3962_1_37 ec65329_3962_1_468

@[reducible] noncomputable def _root_.ec65329_3962_1_538 :
    Nat :=
  Nat.add ec65329_3962_1_317 ec65329_3962_1_438

@[reducible] noncomputable def _root_.ec65329_3962_1_539 :
    Nat :=
  Nat.add ec65329_3962_1_443 ec65329_3962_1_299

@[reducible] noncomputable def _root_.ec65329_3962_1_540 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_262

@[reducible] noncomputable def _root_.ec65329_3962_1_541 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_333

@[reducible] noncomputable def _root_.ec65329_3962_1_542 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_262

@[reducible] noncomputable def _root_.ec65329_3962_1_543 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3962_1_527

@[reducible] noncomputable def _root_.ec65329_3962_1_544 :
    Nat :=
  Nat.mul (nat_lit 3) ec65329_3962_1_529

@[reducible] noncomputable def _root_.ec65329_3962_1_545 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_333

@[reducible] noncomputable def _root_.ec65329_3962_1_546 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_525

@[reducible] noncomputable def _root_.ec65329_3962_1_547 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_529

@[reducible] noncomputable def _root_.ec65329_3962_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_526

@[reducible] noncomputable def _root_.ec65329_3962_1_549 :
    Nat :=
  ec65329_3962_1_28 ec65329_3962_1_530

@[reducible] noncomputable def _root_.ec65329_3962_1_550 :
    Nat :=
  ec65329_3962_1_28 ec65329_3962_1_531

@[reducible] noncomputable def _root_.ec65329_3962_1_551 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_353

@[reducible] noncomputable def _root_.ec65329_3962_1_552 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_353

@[reducible] noncomputable def _root_.ec65329_3962_1_553 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_311

@[reducible] noncomputable def _root_.ec65329_3962_1_554 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_545

@[reducible] noncomputable def _root_.ec65329_3962_1_555 :
    Nat :=
  Nat.add ec65329_3962_1_303 ec65329_3962_1_452

@[reducible] noncomputable def _root_.ec65329_3962_1_556 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_311

@[reducible] noncomputable def _root_.ec65329_3962_1_557 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_546

@[reducible] noncomputable def _root_.ec65329_3962_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_548

@[reducible] noncomputable def _root_.ec65329_3962_1_559 :
    Nat :=
  ec65329_3962_1_20 ec65329_3962_1_538

@[reducible] noncomputable def _root_.ec65329_3962_1_560 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28147109278208000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_57 ec65329_3962_1_362 ec65329_3962_1_385

@[reducible] noncomputable def _root_.ec65329_3962_1_561 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 219895996778496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_48 ec65329_3962_1_362 ec65329_3962_1_382

@[reducible] noncomputable def _root_.ec65329_3962_1_562 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec65329_3962_1_539

@[reducible] noncomputable def _root_.ec65329_3962_1_563 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_3962_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_3962_1_55 ec65329_3962_1_362 ec65329_3962_1_384

@[reducible] noncomputable def _root_.ec65329_3962_1_564 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_331

@[reducible] noncomputable def _root_.ec65329_3962_1_565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_558

@[reducible] noncomputable def _root_.ec65329_3962_1_566 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_366

@[reducible] noncomputable def _root_.ec65329_3962_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_557

@[reducible] noncomputable def _root_.ec65329_3962_1_568 :
    Nat :=
  Nat.add ec65329_3962_1_456 ec65329_3962_1_323

@[reducible] noncomputable def _root_.ec65329_3962_1_569 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_366

@[reducible] noncomputable def _root_.ec65329_3962_1_570 :
    Nat :=
  Nat.add ec65329_3962_1_343 ec65329_3962_1_444

@[reducible] noncomputable def _root_.ec65329_3962_1_571 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_331

@[reducible] noncomputable def _root_.ec65329_3962_1_572 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513

@[reducible] noncomputable def _root_.ec65329_3962_1_574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_565

@[reducible] noncomputable def _root_.ec65329_3962_1_575 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_372

@[reducible] noncomputable def _root_.ec65329_3962_1_577 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_372

@[reducible] noncomputable def _root_.ec65329_3962_1_578 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_356

@[reducible] noncomputable def _root_.ec65329_3962_1_579 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_356

@[reducible] noncomputable def _root_.ec65329_3962_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_567

@[reducible] noncomputable def _root_.ec65329_3962_1_586 :
    Nat :=
  Nat.add ec65329_3962_1_400 ec65329_3962_1_403

@[reducible] noncomputable def _root_.ec65329_3962_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535

@[reducible] noncomputable def _root_.ec65329_3962_1_590 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_391

@[reducible] noncomputable def _root_.ec65329_3962_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_581

@[reducible] noncomputable def _root_.ec65329_3962_1_592 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_367

@[reducible] noncomputable def _root_.ec65329_3962_1_594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_574

@[reducible] noncomputable def _root_.ec65329_3962_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534

@[reducible] noncomputable def _root_.ec65329_3962_1_599 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec65329_3962_1_150 ec65329_3962_1_537

@[reducible] noncomputable def _root_.ec65329_3962_1_601 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_367

@[reducible] noncomputable def _root_.ec65329_3962_1_602 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_391

@[reducible] noncomputable def _root_.ec65329_3962_1_617 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_592

@[reducible] noncomputable def _root_.ec65329_3962_1_618 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_395

@[reducible] noncomputable def _root_.ec65329_3962_1_619 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_374

@[reducible] noncomputable def _root_.ec65329_3962_1_620 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_374

@[reducible] noncomputable def _root_.ec65329_3962_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_591

@[reducible] noncomputable def _root_.ec65329_3962_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 219895996778496) ec65329_3962_1_594

@[reducible] noncomputable def _root_.ec65329_3962_1_623 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_395

@[reducible] noncomputable def _root_.ec65329_3962_1_624 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_622

@[reducible] noncomputable def _root_.ec65329_3962_1_625 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_622

@[reducible] noncomputable def _root_.ec65329_3962_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_621

@[reducible] noncomputable def _root_.ec65329_3962_1_627 :
    Nat :=
  ec65329_3962_1_625 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_628 :
    Nat :=
  ec65329_3962_1_624 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_629 :
    Nat :=
  ec65329_3962_1_428 ec65329_3962_1_412

@[reducible] noncomputable def _root_.ec65329_3962_1_630 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_392

@[reducible] noncomputable def _root_.ec65329_3962_1_631 :
    Nat :=
  ec65329_3962_1_427 ec65329_3962_1_412

@[reducible] noncomputable def _root_.ec65329_3962_1_632 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_392

@[reducible] noncomputable def _root_.ec65329_3962_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_626

@[reducible] noncomputable def _root_.ec65329_3962_1_634 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_402

@[reducible] noncomputable def _root_.ec65329_3962_1_635 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec65329_3962_1_628

@[reducible] noncomputable def _root_.ec65329_3962_1_636 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_402

@[reducible] noncomputable def _root_.ec65329_3962_1_637 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_632

@[reducible] noncomputable def _root_.ec65329_3962_1_638 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec65329_3962_1_627

@[reducible] noncomputable def _root_.ec65329_3962_1_639 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_11

@[reducible] noncomputable def _root_.ec65329_3962_1_640 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_628

@[reducible] noncomputable def _root_.ec65329_3962_1_641 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_3962_1_627

@[reducible] noncomputable def _root_.ec65329_3962_1_642 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_631

@[reducible] noncomputable def _root_.ec65329_3962_1_643 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_629

@[reducible] noncomputable def _root_.ec65329_3962_1_644 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_11

@[reducible] noncomputable def _root_.ec65329_3962_1_645 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_48

@[reducible] noncomputable def _root_.ec65329_3962_1_646 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_639

@[reducible] noncomputable def _root_.ec65329_3962_1_647 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_410

@[reducible] noncomputable def _root_.ec65329_3962_1_648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28147109278208000) ec65329_3962_1_633

@[reducible] noncomputable def _root_.ec65329_3962_1_649 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_48

@[reducible] noncomputable def _root_.ec65329_3962_1_650 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_410

@[reducible] noncomputable def _root_.ec65329_3962_1_651 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_648

@[reducible] noncomputable def _root_.ec65329_3962_1_652 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 54973885684223)) ec65329_3962_1_640

@[reducible] noncomputable def _root_.ec65329_3962_1_653 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_648

@[reducible] noncomputable def _root_.ec65329_3962_1_654 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4799)) ec65329_3962_1_637

@[reducible] noncomputable def _root_.ec65329_3962_1_655 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_422

@[reducible] noncomputable def _root_.ec65329_3962_1_656 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_88

@[reducible] noncomputable def _root_.ec65329_3962_1_657 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3962_1_649

@[reducible] noncomputable def _root_.ec65329_3962_1_658 :
    Nat :=
  ec65329_3962_1_651 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_659 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_88

@[reducible] noncomputable def _root_.ec65329_3962_1_660 :
    Nat :=
  ec65329_3962_1_653 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_661 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_645

@[reducible] noncomputable def _root_.ec65329_3962_1_662 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_422

@[reducible] noncomputable def _root_.ec65329_3962_1_663 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_646

@[reducible] noncomputable def _root_.ec65329_3962_1_664 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_10

@[reducible] noncomputable def _root_.ec65329_3962_1_665 :
    Nat :=
  ec65329_3962_1_455 ec65329_3962_1_442

@[reducible] noncomputable def _root_.ec65329_3962_1_666 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_658

@[reducible] noncomputable def _root_.ec65329_3962_1_667 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_143

@[reducible] noncomputable def _root_.ec65329_3962_1_668 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_655

@[reducible] noncomputable def _root_.ec65329_3962_1_669 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_662

@[reducible] noncomputable def _root_.ec65329_3962_1_670 :
    Nat :=
  Nat.mul (nat_lit 70) ec65329_3962_1_658

@[reducible] noncomputable def _root_.ec65329_3962_1_671 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_143

@[reducible] noncomputable def _root_.ec65329_3962_1_672 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec65329_3962_1_658

@[reducible] noncomputable def _root_.ec65329_3962_1_673 :
    Nat :=
  ec65329_3962_1_457 ec65329_3962_1_442

@[reducible] noncomputable def _root_.ec65329_3962_1_674 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec65329_3962_1_660

@[reducible] noncomputable def _root_.ec65329_3962_1_675 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_10

@[reducible] noncomputable def _root_.ec65329_3962_1_676 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_667

@[reducible] noncomputable def _root_.ec65329_3962_1_677 :
    Nat :=
  Nat.add ec65329_3962_1_357 ec65329_3962_1_550

@[reducible] noncomputable def _root_.ec65329_3962_1_678 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_57

@[reducible] noncomputable def _root_.ec65329_3962_1_679 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_218

@[reducible] noncomputable def _root_.ec65329_3962_1_680 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_57

@[reducible] noncomputable def _root_.ec65329_3962_1_681 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_218

@[reducible] noncomputable def _root_.ec65329_3962_1_682 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_3962_1_664

@[reducible] noncomputable def _root_.ec65329_3962_1_683 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7036763341826229)) ec65329_3962_1_666

@[reducible] noncomputable def _root_.ec65329_3962_1_684 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_108

@[reducible] noncomputable def _root_.ec65329_3962_1_685 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_3962_1_678

@[reducible] noncomputable def _root_.ec65329_3962_1_687 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_3962_1_678

@[reducible] noncomputable def _root_.ec65329_3962_1_688 :
    Nat :=
  Nat.mul (nat_lit 3) ec65329_3962_1_680

@[reducible] noncomputable def _root_.ec65329_3962_1_689 :
    Nat :=
  Nat.add ec65329_3962_1_368 ec65329_3962_1_549

@[reducible] noncomputable def _root_.ec65329_3962_1_690 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_108

@[reducible] noncomputable def _root_.ec65329_3962_1_691 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_297

@[reducible] noncomputable def _root_.ec65329_3962_1_692 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_297

@[reducible] noncomputable def _root_.ec65329_3962_1_693 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_682

@[reducible] noncomputable def _root_.ec65329_3962_1_694 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_145

@[reducible] noncomputable def _root_.ec65329_3962_1_695 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_301

@[reducible] noncomputable def _root_.ec65329_3962_1_696 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_301

@[reducible] noncomputable def _root_.ec65329_3962_1_697 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_145

@[reducible] noncomputable def _root_.ec65329_3962_1_698 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_216

@[reducible] noncomputable def _root_.ec65329_3962_1_699 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_216

@[reducible] noncomputable def _root_.ec65329_3962_1_700 :
    Nat :=
  Nat.add ec65329_3962_1_447 ec65329_3962_1_492

@[reducible] noncomputable def _root_.ec65329_3962_1_701 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_336

@[reducible] noncomputable def _root_.ec65329_3962_1_702 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_697

@[reducible] noncomputable def _root_.ec65329_3962_1_703 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_336

@[reducible] noncomputable def _root_.ec65329_3962_1_704 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_348

@[reducible] noncomputable def _root_.ec65329_3962_1_705 :
    Nat :=
  Nat.add ec65329_3962_1_470 ec65329_3962_1_482

@[reducible] noncomputable def _root_.ec65329_3962_1_706 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_292

@[reducible] noncomputable def _root_.ec65329_3962_1_707 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_292

@[reducible] noncomputable def _root_.ec65329_3962_1_708 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_348

@[reducible] noncomputable def _root_.ec65329_3962_1_709 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 392)) ec65329_3962_1_700

@[reducible] noncomputable def _root_.ec65329_3962_1_710 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_361

@[reducible] noncomputable def _root_.ec65329_3962_1_711 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_302

@[reducible] noncomputable def _root_.ec65329_3962_1_712 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_361

@[reducible] noncomputable def _root_.ec65329_3962_1_713 :
    Nat :=
  Nat.add ec65329_3962_1_478 ec65329_3962_1_491

@[reducible] noncomputable def _root_.ec65329_3962_1_714 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_302

@[reducible] noncomputable def _root_.ec65329_3962_1_715 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_340

@[reducible] noncomputable def _root_.ec65329_3962_1_716 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_375

@[reducible] noncomputable def _root_.ec65329_3962_1_717 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_375

@[reducible] noncomputable def _root_.ec65329_3962_1_718 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_340

@[reducible] noncomputable def _root_.ec65329_3962_1_719 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_346

@[reducible] noncomputable def _root_.ec65329_3962_1_720 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_387

@[reducible] noncomputable def _root_.ec65329_3962_1_721 :
    Nat :=
  Nat.add ec65329_3962_1_479 ec65329_3962_1_518

@[reducible] noncomputable def _root_.ec65329_3962_1_722 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_387

@[reducible] noncomputable def _root_.ec65329_3962_1_723 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_346

@[reducible] noncomputable def _root_.ec65329_3962_1_724 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_363

@[reducible] noncomputable def _root_.ec65329_3962_1_725 :
    Nat :=
  Nat.add ec65329_3962_1_445 ec65329_3962_1_559

@[reducible] noncomputable def _root_.ec65329_3962_1_726 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_399

@[reducible] noncomputable def _root_.ec65329_3962_1_727 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_399

@[reducible] noncomputable def _root_.ec65329_3962_1_728 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_363

@[reducible] noncomputable def _root_.ec65329_3962_1_729 :
    Nat :=
  Nat.add ec65329_3962_1_476 ec65329_3962_1_532

@[reducible] noncomputable def _root_.ec65329_3962_1_730 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_721

@[reducible] noncomputable def _root_.ec65329_3962_1_731 :
    Nat → Nat :=
  Nat.add ec65329_3962_1_727

@[reducible] noncomputable def _root_.ec65329_3962_1_732 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_379

@[reducible] noncomputable def _root_.ec65329_3962_1_733 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_379

@[reducible] noncomputable def _root_.ec65329_3962_1_734 :
    Nat :=
  Nat.add ec65329_3962_1_504 ec65329_3962_1_521

@[reducible] noncomputable def _root_.ec65329_3962_1_735 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_408

@[reducible] noncomputable def _root_.ec65329_3962_1_736 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_408

@[reducible] noncomputable def _root_.ec65329_3962_1_737 :
    Nat :=
  Nat.add ec65329_3962_1_458 ec65329_3962_1_562

@[reducible] noncomputable def _root_.ec65329_3962_1_738 :
    Nat :=
  Nat.add ec65329_3962_1_474 ec65329_3962_1_541

@[reducible] noncomputable def _root_.ec65329_3962_1_739 :
    Nat :=
  Nat.add ec65329_3962_1_475 ec65329_3962_1_547

@[reducible] noncomputable def _root_.ec65329_3962_1_740 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_729

@[reducible] noncomputable def _root_.ec65329_3962_1_741 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_389

@[reducible] noncomputable def _root_.ec65329_3962_1_742 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_420

@[reducible] noncomputable def _root_.ec65329_3962_1_743 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_389

@[reducible] noncomputable def _root_.ec65329_3962_1_744 :
    Nat :=
  Nat.add ec65329_3962_1_454 ec65329_3962_1_577

@[reducible] noncomputable def _root_.ec65329_3962_1_745 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_420

@[reducible] noncomputable def _root_.ec65329_3962_1_746 :
    Nat :=
  Nat.add ec65329_3962_1_566 ec65329_3962_1_460

@[reducible] noncomputable def _root_.ec65329_3962_1_747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1082)) ec65329_3962_1_739

@[reducible] noncomputable def _root_.ec65329_3962_1_748 :
    Nat :=
  ec65329_3962_1_23 ec65329_3962_1_738

@[reducible] noncomputable def _root_.ec65329_3962_1_749 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_398

@[reducible] noncomputable def _root_.ec65329_3962_1_750 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_398

@[reducible] noncomputable def _root_.ec65329_3962_1_751 :
    Nat :=
  Nat.add ec65329_3962_1_552 ec65329_3962_1_489

@[reducible] noncomputable def _root_.ec65329_3962_1_752 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_439

@[reducible] noncomputable def _root_.ec65329_3962_1_753 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_742

@[reducible] noncomputable def _root_.ec65329_3962_1_754 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_439

@[reducible] noncomputable def _root_.ec65329_3962_1_755 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_745

@[reducible] noncomputable def _root_.ec65329_3962_1_756 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_744

@[reducible] noncomputable def _root_.ec65329_3962_1_757 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_746

@[reducible] noncomputable def _root_.ec65329_3962_1_758 :
    Nat → Nat :=
  Nat.add ec65329_3962_1_750

@[reducible] noncomputable def _root_.ec65329_3962_1_759 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_407

@[reducible] noncomputable def _root_.ec65329_3962_1_760 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_451

@[reducible] noncomputable def _root_.ec65329_3962_1_761 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_407

@[reducible] noncomputable def _root_.ec65329_3962_1_762 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_451

@[reducible] noncomputable def _root_.ec65329_3962_1_763 :
    Nat :=
  Nat.mul (nat_lit 65536) ec65329_3962_1_752

@[reducible] noncomputable def _root_.ec65329_3962_1_764 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_462

@[reducible] noncomputable def _root_.ec65329_3962_1_765 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_423

@[reducible] noncomputable def _root_.ec65329_3962_1_766 :
    Nat :=
  Nat.add ec65329_3962_1_506 ec65329_3962_1_571

@[reducible] noncomputable def _root_.ec65329_3962_1_767 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_462

@[reducible] noncomputable def _root_.ec65329_3962_1_768 :
    Nat :=
  Nat.add ec65329_3962_1_551 ec65329_3962_1_522

@[reducible] noncomputable def _root_.ec65329_3962_1_769 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_423

@[reducible] noncomputable def _root_.ec65329_3962_1_770 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_472

@[reducible] noncomputable def _root_.ec65329_3962_1_771 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_433

@[reducible] noncomputable def _root_.ec65329_3962_1_772 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_472

@[reducible] noncomputable def _root_.ec65329_3962_1_773 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_433

@[reducible] noncomputable def _root_.ec65329_3962_1_774 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_768

@[reducible] noncomputable def _root_.ec65329_3962_1_775 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_766

@[reducible] noncomputable def _root_.ec65329_3962_1_776 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_496

@[reducible] noncomputable def _root_.ec65329_3962_1_777 :
    Nat :=
  Nat.add ec65329_3962_1_632 ec65329_3962_1_477

@[reducible] noncomputable def _root_.ec65329_3962_1_778 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_496

@[reducible] noncomputable def _root_.ec65329_3962_1_779 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_448

@[reducible] noncomputable def _root_.ec65329_3962_1_780 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_448

@[reducible] noncomputable def _root_.ec65329_3962_1_781 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_459

@[reducible] noncomputable def _root_.ec65329_3962_1_782 :
    Nat :=
  Nat.add ec65329_3962_1_528 ec65329_3962_1_575

@[reducible] noncomputable def _root_.ec65329_3962_1_783 :
    Nat :=
  Nat.add ec65329_3962_1_533 ec65329_3962_1_579

@[reducible] noncomputable def _root_.ec65329_3962_1_784 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_508

@[reducible] noncomputable def _root_.ec65329_3962_1_785 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_508

@[reducible] noncomputable def _root_.ec65329_3962_1_786 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_459

@[reducible] noncomputable def _root_.ec65329_3962_1_787 :
    Nat :=
  Nat.mul (nat_lit 65536) ec65329_3962_1_779

@[reducible] noncomputable def _root_.ec65329_3962_1_788 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_517

@[reducible] noncomputable def _root_.ec65329_3962_1_789 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_480

@[reducible] noncomputable def _root_.ec65329_3962_1_790 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_480

@[reducible] noncomputable def _root_.ec65329_3962_1_791 :
    Nat :=
  Nat.add ec65329_3962_1_556 ec65329_3962_1_564

@[reducible] noncomputable def _root_.ec65329_3962_1_792 :
    Nat :=
  Nat.add ec65329_3962_1_527 ec65329_3962_1_601

@[reducible] noncomputable def _root_.ec65329_3962_1_793 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_517

@[reducible] noncomputable def _root_.ec65329_3962_1_794 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_3962_1_781

@[reducible] noncomputable def _root_.ec65329_3962_1_795 :
    Nat :=
  Nat.add ec65329_3962_1_498 ec65329_3962_1_642

@[reducible] noncomputable def _root_.ec65329_3962_1_796 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_786

@[reducible] noncomputable def _root_.ec65329_3962_1_797 :
    Nat :=
  Nat.add ec65329_3962_1_619 ec65329_3962_1_518

@[reducible] noncomputable def _root_.ec65329_3962_1_798 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_783

@[reducible] noncomputable def _root_.ec65329_3962_1_799 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_495

@[reducible] noncomputable def _root_.ec65329_3962_1_800 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_495

@[reducible] noncomputable def _root_.ec65329_3962_1_801 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_526

@[reducible] noncomputable def _root_.ec65329_3962_1_802 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_526

@[reducible] noncomputable def _root_.ec65329_3962_1_803 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec65329_3962_1_795

@[reducible] noncomputable def _root_.ec65329_3962_1_804 :
    Nat :=
  ec65329_3962_1_13 ec65329_3962_1_797

@[reducible] noncomputable def _root_.ec65329_3962_1_805 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec65329_3962_1_792

@[reducible] noncomputable def _root_.ec65329_3962_1_806 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_548

@[reducible] noncomputable def _root_.ec65329_3962_1_808 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_548

@[reducible] noncomputable def _root_.ec65329_3962_1_809 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_507

@[reducible] noncomputable def _root_.ec65329_3962_1_810 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_507

@[reducible] noncomputable def _root_.ec65329_3962_1_811 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_516

@[reducible] noncomputable def _root_.ec65329_3962_1_812 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_558

@[reducible] noncomputable def _root_.ec65329_3962_1_813 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_516

@[reducible] noncomputable def _root_.ec65329_3962_1_814 :
    Nat :=
  Nat.add ec65329_3962_1_590 ec65329_3962_1_569

@[reducible] noncomputable def _root_.ec65329_3962_1_815 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_808

@[reducible] noncomputable def _root_.ec65329_3962_1_816 :
    Nat :=
  Nat.add ec65329_3962_1_554 ec65329_3962_1_623

@[reducible] noncomputable def _root_.ec65329_3962_1_817 :
    Nat :=
  Nat.mul (nat_lit 6) ec65329_3962_1_806

@[reducible] noncomputable def _root_.ec65329_3962_1_818 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_558

@[reducible] noncomputable def _root_.ec65329_3962_1_819 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_525

@[reducible] noncomputable def _root_.ec65329_3962_1_820 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_565

@[reducible] noncomputable def _root_.ec65329_3962_1_821 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_565

@[reducible] noncomputable def _root_.ec65329_3962_1_822 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_525

@[reducible] noncomputable def _root_.ec65329_3962_1_823 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_814

@[reducible] noncomputable def _root_.ec65329_3962_1_824 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_574

@[reducible] noncomputable def _root_.ec65329_3962_1_825 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_574

@[reducible] noncomputable def _root_.ec65329_3962_1_826 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_546

@[reducible] noncomputable def _root_.ec65329_3962_1_827 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_546

@[reducible] noncomputable def _root_.ec65329_3962_1_828 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_557

@[reducible] noncomputable def _root_.ec65329_3962_1_829 :
    Nat :=
  ec65329_3962_1_625 ec65329_3962_1_594

@[reducible] noncomputable def _root_.ec65329_3962_1_830 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_557

@[reducible] noncomputable def _root_.ec65329_3962_1_832 :
    Nat :=
  Nat.add ec65329_3962_1_578 ec65329_3962_1_630

@[reducible] noncomputable def _root_.ec65329_3962_1_833 :
    Nat :=
  ec65329_3962_1_624 ec65329_3962_1_594

@[reducible] noncomputable def _root_.ec65329_3962_1_834 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_567

@[reducible] noncomputable def _root_.ec65329_3962_1_835 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_567

@[reducible] noncomputable def _root_.ec65329_3962_1_836 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_829

@[reducible] noncomputable def _root_.ec65329_3962_1_837 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_833

@[reducible] noncomputable def _root_.ec65329_3962_1_838 :
    Nat :=
  Nat.add ec65329_3962_1_673 ec65329_3962_1_544

@[reducible] noncomputable def _root_.ec65329_3962_1_839 :
    Nat :=
  Nat.add ec65329_3962_1_543 ec65329_3962_1_668

@[reducible] noncomputable def _root_.ec65329_3962_1_840 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_581

@[reducible] noncomputable def _root_.ec65329_3962_1_841 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_581

@[reducible] noncomputable def _root_.ec65329_3962_1_842 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec65329_3962_1_839

@[reducible] noncomputable def _root_.ec65329_3962_1_843 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_841

@[reducible] noncomputable def _root_.ec65329_3962_1_844 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_591

@[reducible] noncomputable def _root_.ec65329_3962_1_845 :
    Nat :=
  Nat.add ec65329_3962_1_643 ec65329_3962_1_618

@[reducible] noncomputable def _root_.ec65329_3962_1_846 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_591

@[reducible] noncomputable def _root_.ec65329_3962_1_847 :
    Nat :=
  Nat.add ec65329_3962_1_634 ec65329_3962_1_620

@[reducible] noncomputable def _root_.ec65329_3962_1_849 :
    Nat :=
  Nat.mul (nat_lit 6) ec65329_3962_1_840

@[reducible] noncomputable def _root_.ec65329_3962_1_850 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_621

@[reducible] noncomputable def _root_.ec65329_3962_1_851 :
    Nat :=
  Nat.add ec65329_3962_1_617 ec65329_3962_1_650

@[reducible] noncomputable def _root_.ec65329_3962_1_852 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_621

@[reducible] noncomputable def _root_.ec65329_3962_1_853 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_845

@[reducible] noncomputable def _root_.ec65329_3962_1_854 :
    Nat :=
  ec65329_3962_1_13 ec65329_3962_1_847

@[reducible] noncomputable def _root_.ec65329_3962_1_855 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_626

@[reducible] noncomputable def _root_.ec65329_3962_1_856 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_626

@[reducible] noncomputable def _root_.ec65329_3962_1_857 :
    Nat :=
  ec65329_3962_1_653 ec65329_3962_1_633

@[reducible] noncomputable def _root_.ec65329_3962_1_858 :
    Nat :=
  ec65329_3962_1_651 ec65329_3962_1_633

@[reducible] noncomputable def _root_.ec65329_3962_1_859 :
    Nat :=
  Nat.add ec65329_3962_1_734 ec65329_3962_1_494

@[reducible] noncomputable def _root_.ec65329_3962_1_860 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_3962_1_858

@[reducible] noncomputable def _root_.ec65329_3962_1_861 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_3962_1_857

@[reducible] noncomputable def _root_.ec65329_3962_1_862 :
    Nat :=
  Nat.add ec65329_3962_1_641 ec65329_3962_1_661

@[reducible] noncomputable def _root_.ec65329_3962_1_863 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_859

@[reducible] noncomputable def _root_.ec65329_3962_1_864 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 119295)) ec65329_3962_1_862

@[reducible] noncomputable def _root_.ec65329_3962_1_865 :
    Nat :=
  Nat.add ec65329_3962_1_747 ec65329_3962_1_500

@[reducible] noncomputable def _root_.ec65329_3962_1_866 :
    Nat :=
  Nat.add ec65329_3962_1_497 ec65329_3962_1_751

@[reducible] noncomputable def _root_.ec65329_3962_1_867 :
    Nat :=
  Nat.add ec65329_3962_1_669 ec65329_3962_1_647

@[reducible] noncomputable def _root_.ec65329_3962_1_868 :
    Nat :=
  Nat.add ec65329_3962_1_652 ec65329_3962_1_663

@[reducible] noncomputable def _root_.ec65329_3962_1_869 :
    Nat :=
  Nat.add ec65329_3962_1_656 ec65329_3962_1_671

@[reducible] noncomputable def _root_.ec65329_3962_1_870 :
    Nat :=
  ec65329_3962_1_13 ec65329_3962_1_867

@[reducible] noncomputable def _root_.ec65329_3962_1_871 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_866

@[reducible] noncomputable def _root_.ec65329_3962_1_872 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_869

@[reducible] noncomputable def _root_.ec65329_3962_1_873 :
    Nat :=
  Nat.add ec65329_3962_1_685 ec65329_3962_1_670

@[reducible] noncomputable def _root_.ec65329_3962_1_874 :
    Nat :=
  Nat.add ec65329_3962_1_505 ec65329_3962_1_777

@[reducible] noncomputable def _root_.ec65329_3962_1_875 :
    Nat :=
  Nat.add ec65329_3962_1_679 ec65329_3962_1_691

@[reducible] noncomputable def _root_.ec65329_3962_1_876 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4947350)) ec65329_3962_1_873

@[reducible] noncomputable def _root_.ec65329_3962_1_877 :
    Nat :=
  Nat.add ec65329_3962_1_782 ec65329_3962_1_510

@[reducible] noncomputable def _root_.ec65329_3962_1_878 :
    Nat :=
  Nat.add ec65329_3962_1_716 ec65329_3962_1_635

@[reducible] noncomputable def _root_.ec65329_3962_1_879 :
    Nat :=
  Nat.add ec65329_3962_1_638 ec65329_3962_1_716

@[reducible] noncomputable def _root_.ec65329_3962_1_880 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_874

@[reducible] noncomputable def _root_.ec65329_3962_1_881 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_875

@[reducible] noncomputable def _root_.ec65329_3962_1_882 :
    Nat :=
  Nat.add ec65329_3962_1_690 ec65329_3962_1_694

@[reducible] noncomputable def _root_.ec65329_3962_1_883 :
    Nat :=
  ec65329_3962_1_22 ec65329_3962_1_877

@[reducible] noncomputable def _root_.ec65329_3962_1_884 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 819174)) ec65329_3962_1_879

@[reducible] noncomputable def _root_.ec65329_3962_1_885 :
    Nat :=
  Nat.add ec65329_3962_1_665 ec65329_3962_1_713

@[reducible] noncomputable def _root_.ec65329_3962_1_886 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_882

@[reducible] noncomputable def _root_.ec65329_3962_1_888 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_885

@[reducible] noncomputable def _root_.ec65329_3962_1_889 :
    Nat :=
  Nat.add ec65329_3962_1_791 ec65329_3962_1_540

@[reducible] noncomputable def _root_.ec65329_3962_1_890 :
    Nat :=
  Nat.add ec65329_3962_1_536 ec65329_3962_1_798

@[reducible] noncomputable def _root_.ec65329_3962_1_891 :
    Nat :=
  Nat.add ec65329_3962_1_723 ec65329_3962_1_672

@[reducible] noncomputable def _root_.ec65329_3962_1_892 :
    Nat :=
  Nat.add ec65329_3962_1_676 ec65329_3962_1_716

@[reducible] noncomputable def _root_.ec65329_3962_1_893 :
    Nat :=
  Nat.add ec65329_3962_1_699 ec65329_3962_1_706

@[reducible] noncomputable def _root_.ec65329_3962_1_894 :
    Nat :=
  Nat.add ec65329_3962_1_701 ec65329_3962_1_708

@[reducible] noncomputable def _root_.ec65329_3962_1_895 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_889

@[reducible] noncomputable def _root_.ec65329_3962_1_896 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 409599)) ec65329_3962_1_892

@[reducible] noncomputable def _root_.ec65329_3962_1_897 :
    Nat :=
  Nat.add ec65329_3962_1_726 ec65329_3962_1_681

@[reducible] noncomputable def _root_.ec65329_3962_1_898 :
    Nat :=
  Nat.add ec65329_3962_1_674 ec65329_3962_1_732

@[reducible] noncomputable def _root_.ec65329_3962_1_902 :
    Nat :=
  ec65329_3962_1_30 ec65329_3962_1_893

@[reducible] noncomputable def _root_.ec65329_3962_1_903 :
    Nat :=
  Nat.add ec65329_3962_1_644 ec65329_3962_1_764

@[reducible] noncomputable def _root_.ec65329_3962_1_904 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_897

@[reducible] noncomputable def _root_.ec65329_3962_1_905 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 104855999)) ec65329_3962_1_898

@[reducible] noncomputable def _root_.ec65329_3962_1_906 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_903

@[reducible] noncomputable def _root_.ec65329_3962_1_907 :
    Nat :=
  Nat.add ec65329_3962_1_717 ec65329_3962_1_710

@[reducible] noncomputable def _root_.ec65329_3962_1_908 :
    Nat :=
  Nat.add ec65329_3962_1_712 ec65329_3962_1_722

@[reducible] noncomputable def _root_.ec65329_3962_1_910 :
    Nat :=
  Nat.add ec65329_3962_1_702 ec65329_3962_1_732

@[reducible] noncomputable def _root_.ec65329_3962_1_911 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_907

@[reducible] noncomputable def _root_.ec65329_3962_1_912 :
    Nat :=
  Nat.add ec65329_3962_1_832 ec65329_3962_1_553

@[reducible] noncomputable def _root_.ec65329_3962_1_913 :
    Nat :=
  Nat.add ec65329_3962_1_542 ec65329_3962_1_838

@[reducible] noncomputable def _root_.ec65329_3962_1_914 :
    Nat :=
  Nat.add ec65329_3962_1_718 ec65329_3962_1_723

@[reducible] noncomputable def _root_.ec65329_3962_1_915 :
    Nat :=
  Nat.add ec65329_3962_1_816 ec65329_3962_1_602

@[reducible] noncomputable def _root_.ec65329_3962_1_916 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_908

@[reducible] noncomputable def _root_.ec65329_3962_1_917 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 52427999)) ec65329_3962_1_910

@[reducible] noncomputable def _root_.ec65329_3962_1_918 :
    Nat :=
  Nat.add ec65329_3962_1_703 ec65329_3962_1_755

@[reducible] noncomputable def _root_.ec65329_3962_1_919 :
    Nat :=
  Nat.add ec65329_3962_1_765 ec65329_3962_1_688

@[reducible] noncomputable def _root_.ec65329_3962_1_920 :
    Nat :=
  Nat.add ec65329_3962_1_709 ec65329_3962_1_740

@[reducible] noncomputable def _root_.ec65329_3962_1_921 :
    Nat :=
  Nat.add ec65329_3962_1_749 ec65329_3962_1_698

@[reducible] noncomputable def _root_.ec65329_3962_1_922 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_915

@[reducible] noncomputable def _root_.ec65329_3962_1_923 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_913

@[reducible] noncomputable def _root_.ec65329_3962_1_924 :
    Nat :=
  ec65329_3962_1_34 ec65329_3962_1_912

@[reducible] noncomputable def _root_.ec65329_3962_1_925 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_918

@[reducible] noncomputable def _root_.ec65329_3962_1_926 :
    Nat :=
  Nat.add ec65329_3962_1_756 ec65329_3962_1_705

@[reducible] noncomputable def _root_.ec65329_3962_1_927 :
    Nat :=
  ec65329_3962_1_30 ec65329_3962_1_921

@[reducible] noncomputable def _root_.ec65329_3962_1_928 :
    Nat :=
  Nat.add ec65329_3962_1_808 ec65329_3962_1_645

@[reducible] noncomputable def _root_.ec65329_3962_1_929 :
    Nat :=
  Nat.add ec65329_3962_1_659 ec65329_3962_1_801

@[reducible] noncomputable def _root_.ec65329_3962_1_930 :
    Nat :=
  Nat.add ec65329_3962_1_733 ec65329_3962_1_728

@[reducible] noncomputable def _root_.ec65329_3962_1_931 :
    Nat :=
  ec65329_3962_1_731 ec65329_3962_1_735

@[reducible] noncomputable def _root_.ec65329_3962_1_932 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_928

@[reducible] noncomputable def _root_.ec65329_3962_1_933 :
    Nat :=
  Nat.add ec65329_3962_1_724 ec65329_3962_1_741

@[reducible] noncomputable def _root_.ec65329_3962_1_934 :
    Nat :=
  Nat.add ec65329_3962_1_675 ec65329_3962_1_809

@[reducible] noncomputable def _root_.ec65329_3962_1_935 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_930

@[reducible] noncomputable def _root_.ec65329_3962_1_936 :
    Nat :=
  Nat.add ec65329_3962_1_788 ec65329_3962_1_695

@[reducible] noncomputable def _root_.ec65329_3962_1_937 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_934

@[reducible] noncomputable def _root_.ec65329_3962_1_938 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_933

@[reducible] noncomputable def _root_.ec65329_3962_1_939 :
    Nat :=
  Nat.add ec65329_3962_1_785 ec65329_3962_1_704

@[reducible] noncomputable def _root_.ec65329_3962_1_940 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_936

@[reducible] noncomputable def _root_.ec65329_3962_1_941 :
    Nat :=
  Nat.add ec65329_3962_1_657 ec65329_3962_1_837

@[reducible] noncomputable def _root_.ec65329_3962_1_942 :
    Nat :=
  ec65329_3962_1_758 ec65329_3962_1_759

@[reducible] noncomputable def _root_.ec65329_3962_1_943 :
    Nat :=
  Nat.add ec65329_3962_1_715 ec65329_3962_1_796

@[reducible] noncomputable def _root_.ec65329_3962_1_944 :
    Nat :=
  Nat.add ec65329_3962_1_851 ec65329_3962_1_636

@[reducible] noncomputable def _root_.ec65329_3962_1_945 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec65329_3962_1_941

@[reducible] noncomputable def _root_.ec65329_3962_1_946 :
    Nat :=
  ec65329_3962_1_13 ec65329_3962_1_944

@[reducible] noncomputable def _root_.ec65329_3962_1_947 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_943

@[reducible] noncomputable def _root_.ec65329_3962_1_948 :
    Nat :=
  ec65329_3962_1_731 ec65329_3962_1_793

@[reducible] noncomputable def _root_.ec65329_3962_1_949 :
    Nat :=
  Nat.add ec65329_3962_1_760 ec65329_3962_1_767

@[reducible] noncomputable def _root_.ec65329_3962_1_950 :
    Nat :=
  Nat.add ec65329_3962_1_684 ec65329_3962_1_834

@[reducible] noncomputable def _root_.ec65329_3962_1_951 :
    Nat :=
  Nat.add ec65329_3962_1_841 ec65329_3962_1_680

@[reducible] noncomputable def _root_.ec65329_3962_1_952 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838828799)) ec65329_3962_1_951

@[reducible] noncomputable def _root_.ec65329_3962_1_953 :
    Nat :=
  Nat.add ec65329_3962_1_753 ec65329_3962_1_784

@[reducible] noncomputable def _root_.ec65329_3962_1_954 :
    Nat :=
  Nat.add ec65329_3962_1_804 ec65329_3962_1_730

@[reducible] noncomputable def _root_.ec65329_3962_1_955 :
    Nat :=
  Nat.add ec65329_3962_1_828 ec65329_3962_1_711

@[reducible] noncomputable def _root_.ec65329_3962_1_956 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_953

@[reducible] noncomputable def _root_.ec65329_3962_1_957 :
    Nat :=
  Nat.add ec65329_3962_1_770 ec65329_3962_1_776

@[reducible] noncomputable def _root_.ec65329_3962_1_958 :
    Nat :=
  Nat.add ec65329_3962_1_773 ec65329_3962_1_780

@[reducible] noncomputable def _root_.ec65329_3962_1_959 :
    Nat :=
  Nat.add ec65329_3962_1_827 ec65329_3962_1_719

@[reducible] noncomputable def _root_.ec65329_3962_1_960 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_955

@[reducible] noncomputable def _root_.ec65329_3962_1_961 :
    Nat :=
  Nat.add ec65329_3962_1_803 ec65329_3962_1_757

@[reducible] noncomputable def _root_.ec65329_3962_1_962 :
    Nat :=
  Nat.add ec65329_3962_1_812 ec65329_3962_1_745

@[reducible] noncomputable def _root_.ec65329_3962_1_963 :
    Nat :=
  Nat.add ec65329_3962_1_771 ec65329_3962_1_786

@[reducible] noncomputable def _root_.ec65329_3962_1_964 :
    Nat :=
  Nat.add ec65329_3962_1_687 ec65329_3962_1_860

@[reducible] noncomputable def _root_.ec65329_3962_1_965 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_963

@[reducible] noncomputable def _root_.ec65329_3962_1_966 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_962

@[reducible] noncomputable def _root_.ec65329_3962_1_967 :
    Nat :=
  Nat.add ec65329_3962_1_748 ec65329_3962_1_823

@[reducible] noncomputable def _root_.ec65329_3962_1_968 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638449)) ec65329_3962_1_964

@[reducible] noncomputable def _root_.ec65329_3962_1_969 :
    Nat :=
  ec65329_3962_1_758 ec65329_3962_1_830

@[reducible] noncomputable def _root_.ec65329_3962_1_970 :
    Nat :=
  Nat.add ec65329_3962_1_800 ec65329_3962_1_810

@[reducible] noncomputable def _root_.ec65329_3962_1_971 :
    Nat :=
  Nat.add ec65329_3962_1_802 ec65329_3962_1_817

@[reducible] noncomputable def _root_.ec65329_3962_1_972 :
    Nat :=
  Nat.add ec65329_3962_1_794 ec65329_3962_1_826

@[reducible] noncomputable def _root_.ec65329_3962_1_973 :
    Nat :=
  Nat.add ec65329_3962_1_693 ec65329_3962_1_876

@[reducible] noncomputable def _root_.ec65329_3962_1_974 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_971

@[reducible] noncomputable def _root_.ec65329_3962_1_975 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_972

@[reducible] noncomputable def _root_.ec65329_3962_1_976 :
    Nat :=
  Nat.add ec65329_3962_1_820 ec65329_3962_1_818

@[reducible] noncomputable def _root_.ec65329_3962_1_977 :
    Nat :=
  Nat.add ec65329_3962_1_811 ec65329_3962_1_822

@[reducible] noncomputable def _root_.ec65329_3962_1_978 :
    Nat :=
  Nat.add ec65329_3962_1_815 ec65329_3962_1_825

@[reducible] noncomputable def _root_.ec65329_3962_1_979 :
    Nat :=
  Nat.add ec65329_3962_1_844 ec65329_3962_1_786

@[reducible] noncomputable def _root_.ec65329_3962_1_980 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_976

@[reducible] noncomputable def _root_.ec65329_3962_1_981 :
    Nat :=
  ec65329_3962_1_27 ec65329_3962_1_979

@[reducible] noncomputable def _root_.ec65329_3962_1_982 :
    Nat :=
  Nat.add ec65329_3962_1_696 ec65329_3962_1_894

@[reducible] noncomputable def _root_.ec65329_3962_1_983 :
    Nat :=
  Nat.add ec65329_3962_1_836 ec65329_3962_1_824

@[reducible] noncomputable def _root_.ec65329_3962_1_985 :
    Nat :=
  Nat.add ec65329_3962_1_805 ec65329_3962_1_854

@[reducible] noncomputable def _root_.ec65329_3962_1_986 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_982

@[reducible] noncomputable def _root_.ec65329_3962_1_988 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_983

@[reducible] noncomputable def _root_.ec65329_3962_1_989 :
    Nat :=
  Nat.add ec65329_3962_1_871 ec65329_3962_1_774

@[reducible] noncomputable def _root_.ec65329_3962_1_990 :
    Nat :=
  Nat.add ec65329_3962_1_763 ec65329_3962_1_878

@[reducible] noncomputable def _root_.ec65329_3962_1_991 :
    Nat :=
  Nat.add ec65329_3962_1_835 ec65329_3962_1_849

@[reducible] noncomputable def _root_.ec65329_3962_1_992 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_991

@[reducible] noncomputable def _root_.ec65329_3962_1_993 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec65329_3962_1_990

@[reducible] noncomputable def _root_.ec65329_3962_1_994 :
    Nat :=
  Nat.add ec65329_3962_1_850 ec65329_3962_1_846

@[reducible] noncomputable def _root_.ec65329_3962_1_995 :
    Nat :=
  Nat.add ec65329_3962_1_714 ec65329_3962_1_914

@[reducible] noncomputable def _root_.ec65329_3962_1_996 :
    Nat :=
  Nat.add ec65329_3962_1_843 ec65329_3962_1_856

@[reducible] noncomputable def _root_.ec65329_3962_1_997 :
    Nat :=
  ec65329_3962_1_27 ec65329_3962_1_994

@[reducible] noncomputable def _root_.ec65329_3962_1_1000 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_995

@[reducible] noncomputable def _root_.ec65329_3962_1_1001 :
    Nat :=
  Nat.add ec65329_3962_1_775 ec65329_3962_1_888

@[reducible] noncomputable def _root_.ec65329_3962_1_1002 :
    Nat :=
  Nat.add ec65329_3962_1_861 ec65329_3962_1_855

@[reducible] noncomputable def _root_.ec65329_3962_1_1003 :
    Nat :=
  Nat.add ec65329_3962_1_787 ec65329_3962_1_891

@[reducible] noncomputable def _root_.ec65329_3962_1_1004 :
    Nat :=
  Nat.add ec65329_3962_1_870 ec65329_3962_1_842

@[reducible] noncomputable def _root_.ec65329_3962_1_1005 :
    Nat :=
  ec65329_3962_1_27 ec65329_3962_1_1002

@[reducible] noncomputable def _root_.ec65329_3962_1_1006 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3199)) ec65329_3962_1_1003

@[reducible] noncomputable def _root_.ec65329_3962_1_1007 :
    Nat :=
  Nat.add ec65329_3962_1_720 ec65329_3962_1_931

@[reducible] noncomputable def _root_.ec65329_3962_1_1008 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1007

@[reducible] noncomputable def _root_.ec65329_3962_1_1009 :
    Nat :=
  Nat.add ec65329_3962_1_864 ec65329_3962_1_872

@[reducible] noncomputable def _root_.ec65329_3962_1_1010 :
    Nat :=
  Nat.add ec65329_3962_1_772 ec65329_3962_1_929

@[reducible] noncomputable def _root_.ec65329_3962_1_1011 :
    Nat :=
  Nat.add ec65329_3962_1_789 ec65329_3962_1_919

@[reducible] noncomputable def _root_.ec65329_3962_1_1012 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1010

@[reducible] noncomputable def _root_.ec65329_3962_1_1013 :
    Nat :=
  Nat.add ec65329_3962_1_939 ec65329_3962_1_762

@[reducible] noncomputable def _root_.ec65329_3962_1_1014 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_1011

@[reducible] noncomputable def _root_.ec65329_3962_1_1015 :
    Nat :=
  Nat.add ec65329_3962_1_968 ec65329_3962_1_683

@[reducible] noncomputable def _root_.ec65329_3962_1_1016 :
    Nat :=
  Nat.add ec65329_3962_1_743 ec65329_3962_1_942

@[reducible] noncomputable def _root_.ec65329_3962_1_1017 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1013

@[reducible] noncomputable def _root_.ec65329_3962_1_1018 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_1016

@[reducible] noncomputable def _root_.ec65329_3962_1_1019 :
    Nat :=
  Nat.add ec65329_3962_1_883 ec65329_3962_1_863

@[reducible] noncomputable def _root_.ec65329_3962_1_1020 :
    Nat :=
  Nat.add ec65329_3962_1_949 ec65329_3962_1_754

@[reducible] noncomputable def _root_.ec65329_3962_1_1021 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1020

@[reducible] noncomputable def _root_.ec65329_3962_1_1022 :
    Nat :=
  Nat.add ec65329_3962_1_736 ec65329_3962_1_957

@[reducible] noncomputable def _root_.ec65329_3962_1_1023 :
    Nat :=
  Nat.add ec65329_3962_1_865 ec65329_3962_1_890

@[reducible] noncomputable def _root_.ec65329_3962_1_1024 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1022

@[reducible] noncomputable def _root_.ec65329_3962_1_1025 :
    Nat :=
  Nat.add ec65329_3962_1_778 ec65329_3962_1_948

@[reducible] noncomputable def _root_.ec65329_3962_1_1026 :
    Nat :=
  ec65329_3962_1_18 ec65329_3962_1_1025

@[reducible] noncomputable def _root_.ec65329_3962_1_1027 :
    Nat :=
  Nat.add ec65329_3962_1_769 ec65329_3962_1_958

@[reducible] noncomputable def _root_.ec65329_3962_1_1028 :
    Nat :=
  Nat.add ec65329_3962_1_922 ec65329_3962_1_853

@[reducible] noncomputable def _root_.ec65329_3962_1_1029 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_1027

@[reducible] noncomputable def _root_.ec65329_3962_1_1030 :
    Nat :=
  Nat.add ec65329_3962_1_813 ec65329_3962_1_950

@[reducible] noncomputable def _root_.ec65329_3962_1_1031 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_1030

@[reducible] noncomputable def _root_.ec65329_3962_1_1032 :
    Nat :=
  Nat.add ec65329_3962_1_959 ec65329_3962_1_799

@[reducible] noncomputable def _root_.ec65329_3962_1_1033 :
    Nat :=
  Nat.add ec65329_3962_1_884 ec65329_3962_1_896

@[reducible] noncomputable def _root_.ec65329_3962_1_1035 :
    Nat :=
  Nat.add ec65329_3962_1_904 ec65329_3962_1_881

@[reducible] noncomputable def _root_.ec65329_3962_1_1036 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_1032

@[reducible] noncomputable def _root_.ec65329_3962_1_1037 :
    Nat :=
  Nat.add ec65329_3962_1_923 ec65329_3962_1_880

@[reducible] noncomputable def _root_.ec65329_3962_1_1038 :
    Nat :=
  Nat.add ec65329_3962_1_761 ec65329_3962_1_977

@[reducible] noncomputable def _root_.ec65329_3962_1_1039 :
    Nat :=
  Nat.add ec65329_3962_1_970 ec65329_3962_1_790

@[reducible] noncomputable def _root_.ec65329_3962_1_1040 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_1038

@[reducible] noncomputable def _root_.ec65329_3962_1_1041 :
    Nat :=
  Nat.add ec65329_3962_1_819 ec65329_3962_1_969

@[reducible] noncomputable def _root_.ec65329_3962_1_1042 :
    Nat :=
  ec65329_3962_1_26 ec65329_3962_1_1039

@[reducible] noncomputable def _root_.ec65329_3962_1_1043 :
    Nat :=
  Nat.add ec65329_3962_1_886 ec65329_3962_1_927

@[reducible] noncomputable def _root_.ec65329_3962_1_1044 :
    Nat :=
  ec65329_3962_1_12 ec65329_3962_1_1041

@[reducible] noncomputable def _root_.ec65329_3962_1_1045 :
    Nat :=
  Nat.add ec65329_3962_1_924 ec65329_3962_1_895

@[reducible] noncomputable def _root_.ec65329_3962_1_1046 :
    Nat :=
  Nat.add ec65329_3962_1_978 ec65329_3962_1_821

@[reducible] noncomputable def _root_.ec65329_3962_1_1047 :
    Nat :=
  Nat.add ec65329_3962_1_902 ec65329_3962_1_935

@[reducible] noncomputable def _root_.ec65329_3962_1_1048 :
    Nat :=
  ec65329_3962_1_5 ec65329_3962_1_1046

@[reducible] noncomputable def _root_.ec65329_3962_1_1050 :
    Nat :=
  Nat.add ec65329_3962_1_925 ec65329_3962_1_956

@[reducible] noncomputable def _root_.ec65329_3962_1_1051 :
    Nat :=
  Nat.add ec65329_3962_1_996 ec65329_3962_1_852

@[reducible] noncomputable def _root_.ec65329_3962_1_1052 :
    Nat :=
  Nat.add ec65329_3962_1_920 ec65329_3962_1_967

@[reducible] noncomputable def _root_.ec65329_3962_1_1053 :
    Nat :=
  ec65329_3962_1_27 ec65329_3962_1_1051

@[reducible] noncomputable def _root_.ec65329_3962_1_1054 :
    Nat :=
  Nat.add ec65329_3962_1_993 ec65329_3962_1_868

@[reducible] noncomputable def _root_.ec65329_3962_1_1055 :
    Nat :=
  Nat.add ec65329_3962_1_654 ec65329_3962_1_1037

@[reducible] noncomputable def _root_.ec65329_3962_1_1056 :
    Nat :=
  Nat.add ec65329_3962_1_945 ec65329_3962_1_966

@[reducible] noncomputable def _root_.ec65329_3962_1_1057 :
    Nat :=
  Nat.add ec65329_3962_1_974 ec65329_3962_1_932

@[reducible] noncomputable def _root_.ec65329_3962_1_1058 :
    Nat :=
  Nat.add ec65329_3962_1_965 ec65329_3962_1_960

@[reducible] noncomputable def _root_.ec65329_3962_1_1059 :
    Nat :=
  Nat.add ec65329_3962_1_947 ec65329_3962_1_975

@[reducible] noncomputable def _root_.ec65329_3962_1_1060 :
    Nat :=
  Nat.add ec65329_3962_1_940 ec65329_3962_1_986

@[reducible] noncomputable def _root_.ec65329_3962_1_1061 :
    Nat :=
  Nat.add ec65329_3962_1_992 ec65329_3962_1_952

@[reducible] noncomputable def _root_.ec65329_3962_1_1062 :
    Nat :=
  Nat.add ec65329_3962_1_916 ec65329_3962_1_1012

@[reducible] noncomputable def _root_.ec65329_3962_1_1063 :
    Nat :=
  Nat.add ec65329_3962_1_917 ec65329_3962_1_1014

@[reducible] noncomputable def _root_.ec65329_3962_1_1064 :
    Nat :=
  Nat.add ec65329_3962_1_946 ec65329_3962_1_1004

@[reducible] noncomputable def _root_.ec65329_3962_1_1065 :
    Nat :=
  Nat.add ec65329_3962_1_1021 ec65329_3962_1_906

@[reducible] noncomputable def _root_.ec65329_3962_1_1066 :
    Nat :=
  Nat.add ec65329_3962_1_905 ec65329_3962_1_1029

@[reducible] noncomputable def _root_.ec65329_3962_1_1067 :
    Nat :=
  Nat.add ec65329_3962_1_938 ec65329_3962_1_1031

@[reducible] noncomputable def _root_.ec65329_3962_1_1068 :
    Nat :=
  Nat.add ec65329_3962_1_1005 ec65329_3962_1_981

@[reducible] noncomputable def _root_.ec65329_3962_1_1069 :
    Nat :=
  Nat.add ec65329_3962_1_1028 ec65329_3962_1_961

@[reducible] noncomputable def _root_.ec65329_3962_1_1070 :
    Nat :=
  Nat.add ec65329_3962_1_1015 ec65329_3962_1_973

@[reducible] noncomputable def _root_.ec65329_3962_1_1071 :
    Nat :=
  Nat.add ec65329_3962_1_1042 ec65329_3962_1_937

@[reducible] noncomputable def _root_.ec65329_3962_1_1072 :
    Nat :=
  Nat.add ec65329_3962_1_1019 ec65329_3962_1_989

@[reducible] noncomputable def _root_.ec65329_3962_1_1073 :
    Nat :=
  Nat.add ec65329_3962_1_954 ec65329_3962_1_1045

@[reducible] noncomputable def _root_.ec65329_3962_1_1074 :
    Nat :=
  Nat.add ec65329_3962_1_1000 ec65329_3962_1_1018

@[reducible] noncomputable def _root_.ec65329_3962_1_1075 :
    Nat :=
  Nat.add ec65329_3962_1_911 ec65329_3962_1_1050

@[reducible] noncomputable def _root_.ec65329_3962_1_1076 :
    Nat :=
  Nat.add ec65329_3962_1_926 ec65329_3962_1_1052

@[reducible] noncomputable def _root_.ec65329_3962_1_1077 :
    Nat :=
  Nat.add ec65329_3962_1_1008 ec65329_3962_1_1024

@[reducible] noncomputable def _root_.ec65329_3962_1_1078 :
    Nat :=
  Nat.add ec65329_3962_1_980 ec65329_3962_1_1048

@[reducible] noncomputable def _root_.ec65329_3962_1_1079 :
    Nat :=
  Nat.add ec65329_3962_1_1026 ec65329_3962_1_1017

@[reducible] noncomputable def _root_.ec65329_3962_1_1080 :
    Nat :=
  Nat.add ec65329_3962_1_1040 ec65329_3962_1_1006

@[reducible] noncomputable def _root_.ec65329_3962_1_1081 :
    Nat :=
  Nat.add ec65329_3962_1_1009 ec65329_3962_1_1035

@[reducible] noncomputable def _root_.ec65329_3962_1_1082 :
    Nat :=
  Nat.add ec65329_3962_1_997 ec65329_3962_1_1053

@[reducible] noncomputable def _root_.ec65329_3962_1_1083 :
    Nat :=
  Nat.add ec65329_3962_1_988 ec65329_3962_1_1056

@[reducible] noncomputable def _root_.ec65329_3962_1_1084 :
    Nat :=
  Nat.add ec65329_3962_1_1044 ec65329_3962_1_1036

@[reducible] noncomputable def _root_.ec65329_3962_1_1085 :
    Nat :=
  Nat.add ec65329_3962_1_1001 ec65329_3962_1_1055

@[reducible] noncomputable def _root_.ec65329_3962_1_1086 :
    Nat :=
  Nat.add ec65329_3962_1_1043 ec65329_3962_1_1047

@[reducible] noncomputable def _root_.ec65329_3962_1_1087 :
    Nat :=
  Nat.add ec65329_3962_1_985 ec65329_3962_1_1064

@[reducible] noncomputable def _root_.ec65329_3962_1_1088 :
    Nat :=
  Nat.add ec65329_3962_1_1065 ec65329_3962_1_1033

@[reducible] noncomputable def _root_.ec65329_3962_1_1089 :
    Nat :=
  Nat.add ec65329_3962_1_1059 ec65329_3962_1_1061

@[reducible] noncomputable def _root_.ec65329_3962_1_1090 :
    Nat :=
  Nat.add ec65329_3962_1_1062 ec65329_3962_1_1060

@[reducible] noncomputable def _root_.ec65329_3962_1_1091 :
    Nat :=
  Nat.add ec65329_3962_1_1067 ec65329_3962_1_1058

@[reducible] noncomputable def _root_.ec65329_3962_1_1092 :
    Nat :=
  Nat.add ec65329_3962_1_1066 ec65329_3962_1_1063

@[reducible] noncomputable def _root_.ec65329_3962_1_1093 :
    Nat :=
  Nat.add ec65329_3962_1_1054 ec65329_3962_1_1081

@[reducible] noncomputable def _root_.ec65329_3962_1_1094 :
    Nat :=
  Nat.add ec65329_3962_1_1057 ec65329_3962_1_1078

@[reducible] noncomputable def _root_.ec65329_3962_1_1095 :
    Nat :=
  Nat.add ec65329_3962_1_1023 ec65329_3962_1_1087

@[reducible] noncomputable def _root_.ec65329_3962_1_1096 :
    Nat :=
  Nat.add ec65329_3962_1_1069 ec65329_3962_1_1072

@[reducible] noncomputable def _root_.ec65329_3962_1_1098 :
    Nat :=
  Nat.add ec65329_3962_1_1082 ec65329_3962_1_1068

@[reducible] noncomputable def _root_.ec65329_3962_1_1099 :
    Nat :=
  Nat.add ec65329_3962_1_1074 ec65329_3962_1_1080

@[reducible] noncomputable def _root_.ec65329_3962_1_1100 :
    Nat :=
  Nat.add ec65329_3962_1_1077 ec65329_3962_1_1079

@[reducible] noncomputable def _root_.ec65329_3962_1_1101 :
    Nat :=
  Nat.add ec65329_3962_1_1084 ec65329_3962_1_1071

@[reducible] noncomputable def _root_.ec65329_3962_1_1102 :
    Nat :=
  Nat.add ec65329_3962_1_1070 ec65329_3962_1_1086

@[reducible] noncomputable def _root_.ec65329_3962_1_1103 :
    Nat :=
  Nat.add ec65329_3962_1_1073 ec65329_3962_1_1085

@[reducible] noncomputable def _root_.ec65329_3962_1_1104 :
    Nat :=
  Nat.add ec65329_3962_1_1083 ec65329_3962_1_1090

@[reducible] noncomputable def _root_.ec65329_3962_1_1105 :
    Nat :=
  Nat.add ec65329_3962_1_1075 ec65329_3962_1_1094

@[reducible] noncomputable def _root_.ec65329_3962_1_1106 :
    Nat :=
  Nat.add ec65329_3962_1_1100 ec65329_3962_1_1088

@[reducible] noncomputable def _root_.ec65329_3962_1_1107 :
    Nat :=
  Nat.add ec65329_3962_1_1089 ec65329_3962_1_1098

@[reducible] noncomputable def _root_.ec65329_3962_1_1108 :
    Nat :=
  Nat.add ec65329_3962_1_1091 ec65329_3962_1_1099

@[reducible] noncomputable def _root_.ec65329_3962_1_1109 :
    Nat :=
  Nat.add ec65329_3962_1_1101 ec65329_3962_1_1092

@[reducible] noncomputable def _root_.ec65329_3962_1_1110 :
    Nat :=
  Nat.add ec65329_3962_1_1093 ec65329_3962_1_1105

@[reducible] noncomputable def _root_.ec65329_3962_1_1111 :
    Nat :=
  Nat.add ec65329_3962_1_1102 ec65329_3962_1_1107

@[reducible] noncomputable def _root_.ec65329_3962_1_1112 :
    Nat :=
  Nat.add ec65329_3962_1_1104 ec65329_3962_1_1106

@[reducible] noncomputable def _root_.ec65329_3962_1_1113 :
    Nat :=
  Nat.add ec65329_3962_1_1108 ec65329_3962_1_1109

@[reducible] noncomputable def _root_.ec65329_4070_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) ec65329_4070_1_22

@[reducible] noncomputable def _root_.ec65329_4070_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_4070_1_1

@[reducible] noncomputable def _root_.ec65329_4070_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_4070_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_4070_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) ec65329_4070_1_1

@[reducible] noncomputable def _root_.ec65329_4070_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_4070_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_4070_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) ec65329_4070_1_18

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JointRadical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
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

/-- Joint radical bound on the product of marked lines. -/
@[expose] def JointRadicalBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (η : ℝ), 0 < η →
  ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (z : ι → K),
    MvPolynomial.aeval z P ≠ 0 → (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
    (1 - η) * (∑ i, height (z i)) ≤ Gauge.mean (jointRad z) + C * cost u K

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_UniformBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear forms bound with effective degree control (interface)

A version of the paper's thm:forms with the following conventions.

* It's enough to handle unimodular frames over ℤ as basis changes, and
  we allow a list of just some bases.
* View a "basis" as an arbitrary tuple indexing entries in a finite tuple
  of form-values. They are not required actually independent or even
  nonrepeating; the change of basis data and pointwise relations are
  the only hypotheses connecting them.
* Rather than the field cost involving generators, already use the simpler
  (larger) one involving the degree and discriminant.
* State for arbitrary local selection function (in particular can
  select the maximizing basis at each place).
* "Effective" here refers just to an upper bound for the degree, and
  is expressed for an integer parameter `E` which scales as 1/ε.
  No control on the height of the equation or on the constant in the
  Diophantine bound.

`α` indexes coordinates in a basis, `β` indexes bases,
`γ` indexes form-values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Linear forms bound interface. `idx` gives the list of indices of the
entries in each basis. `M` is to take basis coordinates *to* reference
basis coordinates. `deg` is the function giving the degree of the
exceptional polynomial from the number of coordinates in a basis,
number of bases, and parameter `E`. -/
def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_RamificationMean
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

section
variable (F : Type) [Field F] [NumberField F]

variable {E : Type} [Field E] [NumberField E]

variable [Algebra F E]

/-- Local relative ramification charge at the normalization for Gauge.mean. -/
def localCharge (w : Place E) : ℝ := step (w.comap (algebraMap F E)) - step w

end

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JointRadicalBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
open Fintype (card)

variable {ι K : Type} [Field K]

namespace JointRadicalBound

/-! ### Frames -/

/-! ### Exception -/

/-! ### Height calculation -/

variable [NumberField K]

variable [Fintype ι]

def sel (z : ι → K) (v : Place K) (i : ι) : Bool :=
  decide (v.abv (1 - z i) ≤ v.abv (z i))

/-! ### Conclusion -/

end JointRadicalBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Factorization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
open Fintype (card)

variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}

/-- Exact factorization up to rescaling, with factor size bounds.
`C` is a constant for absorbing box errors. -/
structure Factored {τ : Type} [Fintype τ] (E : ℕ) (C : ℝ) (a : γ → K)
    (r : τ → γ → ℕ) where
  g : τ → K
  exact : ∃ c : K, c ≠ 0 ∧ ∀ j, ∏ e, g e ^ r e j = c * a j
  m : τ → ℝ
  nonneg (e) : 0 ≤ m e
  budget (j) : ∑ e, r e j * m e = projectiveHeight a
  factors (v : Place K) : ∃ D, Splits E r a v D ∧ ∀ e,
    v.abv (g e) ≤ exp (arch v (m e + C * fieldLoss K) - D e)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_ProbeSavings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Filter
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K σ : Type} [Field K] [NumberField K]

/-- Positive excess relative to the linear forms bound before adding
the field cost. -/
def Win [Fintype α] [Fintype γ] (idx : β → α → γ) (E : ℕ)
    (a : γ → K) : Prop :=
  ∃ sel : Place K → β,
    factor α γ E * projectiveHeight a + radical a <
    mean (fun v => ∑ i, lam a v (idx (sel v) i))

/-- Probe-saving theorem. -/
def SavingsBound : Prop :=
  ∀ (α β γ : Type)
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    (idx : β → α → γ) (E : ℕ) (ρ : ℝ),
  10 * card α ≤ E → 0 < ρ → ρ ≤ 1 / (10 * E : ℝ) →
  ∀ᶠ k : ℕ in atTop,
    ∃ (τ σ : Type) (_ : Fintype τ) (_ : DecidableEq τ)
      (_ : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
      (plans : Set (ProbePlan idx τ σ E k)), plans.Finite ∧
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
      C * fieldLoss K ≤ projectiveHeight a → (∀ j, a j ≠ 0) → Win idx E a →
      ∃ F ∈ plans, ∃ z : σ → 𝓞 K,
        (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧
        Modest k (projectiveHeight a) z ∧
        ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_BoundedHeightField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Working field. -/
def K : Type := Ultrafield.bddHeight (F := s.F) s.tends

@[no_expose] instance instFieldK : Field s.K :=
  (inferInstance : Field (Ultrafield.bddHeight (F := s.F) s.tends))

def inc : s.K →+* Ultrafield s.u s.F :=
  (Ultrafield.bddHeight (F := s.F) s.tends).subtype

instance instCharZeroK : CharZero s.K :=
  (inferInstance : CharZero (Ultrafield.bddHeight (F := s.F) s.tends))

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AsymptoticBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
variable (s : Stage)

/-- Chosen representatives. -/
def ev (x : s.K) : ∀ i, s.F i :=
  (s.inc x).rep

variable {s} {I : Type}

/-- Admissible test sets. They eventually include the places over any
fixed prime, as well as the poles of the tuple. This is convenient for
transferring exact valuative inequalities applied outside these sets. -/
structure Admissible (x : I → s.K) (S : ∀ i, Finset (Place (s.F i))) : Prop where
  exhaust (p : Option Nat.Primes) : ∀ᶠ i in s.u, ∀ v, v.base = p → v ∈ S i
  poles : ∀ᶠ i in s.u, ∀ v : Place (s.F i), v ∉ S i → ∀ k, v.abv (s.ev (x k) i) ≤ 1
  small : ∃ C : ℝ, ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * ArithmeticJacobian.step v) ≤ C * s.H i

/-- Asymptotic version of (JT) for a finite set of expressions. Instead
of taking maximum, allow any choice of expression at each place. -/
def Good (x : I → s.K) (J : Finset s.K) : Prop :=
  ∀ (S : ∀ i, Finset (Place (s.F i))), Admissible x S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.u, ∀ j : Place (s.F i) → s.K,
    (∀ v, j v ∈ J) →
      (∑ v ∈ S i, v.weight * (Real.log (v.abv (s.ev (j v) i)) - ArithmeticJacobian.step v)) ≤ ε * s.H i

def SeparatedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, Separated x j) → Good x J

def GeneratedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, ∃ l, Generated x j l) → Good x J

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Compactness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section

structure Spot (s : Stage) where
  l : Ultrafilter s.Site
  proj : Tendsto Sigma.fst l.toFilter s.u.toFilter
  O : ValuationSubring s.K
  rat : ∀ q, algebraMap ℚ s.K q ∈ O
  test {x y : s.K} {a b : ∀ i, s.F i} :
    Ultrafield.mk a = s.inc x → Ultrafield.mk b = s.inc y →
      (O.valuation x ≤ O.valuation y ↔ ∃ C : Error,
        ∀ᶠ z in l.toFilter, z.2.abv (a z.1) ≤ Real.exp (C z.2.base) * z.2.abv (b z.1))

end

namespace Spot

variable {s : Stage}

@[expose] def Escapes (p : Spot s) : Prop :=
  ∀ v, ∀ᶠ z in p.l.toFilter, z.2.base ≠ v

end Spot
end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Evaluation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic identities on representatives, valid eventually. -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

variable (s : Stage)

@[simp] lemma mk_ev (x : s.K) :
    Ultrafield.mk (s.ev x) = s.inc x :=
  Ultrafield.mk_rep _

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_FiniteChartFamily
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A chart menu

Data for upgrading the Jacobian bound from generated expressions to
an arbitrary finite menu of rational charts. Each chart is a tuple of
nonzero rational functions whose logarithmic Jacobian is nonzero. We
keep these Jacobians up to a common rational factor, independent of
chart (it cancels by the product formula).
-/

section

noncomputable section
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

structure Menu (s : Stage) (I A : Type) where
  x : I → s.K
  independent : AlgebraicIndependent ℚ x
  ℓ : Ω[s.K⁄ℚ] [⋀^I]→ₗ[s.K] s.K
  norm : ℓ (D ℚ s.K ∘ x) = 1
  f : A → I → s.K
  J : A → s.K
  scale : s.K
  jac (a) : ℓ (dlog ℚ ∘ f a) = scale * J a
  tests : Finset s.K
  mem_x (k) : x k ∈ tests
  mem_f (a k) : f a k ∈ tests
  mem_J (a) : J a ∈ tests
  mem_scale : scale ∈ tests
  nonzero {t} : t ∈ tests → t ≠ 0
  rational : ∀ t ∈ tests, t ∈ IntermediateField.adjoin ℚ (Set.range x)

namespace Menu
variable {s : Stage} {I A : Type} (m : Menu s I A)

def score (i) (v : Place (s.F i)) (a : A) : ℝ :=
  Real.log (v.abv (s.ev (m.J a) i)) -
    ArithmeticJacobian.penalty v (fun k => s.ev (m.f a k) i)

end Menu
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalInterpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local interpolation principle: analytic part

This is a version of Main Lemma "Local interpolation" (`lem:switch`).
We work in the stage field (generic sequences of moderate height),
where the formal logarithmic Jacobians are just field elements. A family
need only interpolate the Jacobians in the precise sense stated below;
how they arise plays no role in this analytic argument.

At a switch, a violation of (JT) for a source list would transfer to a
violation for an interpolated target list, supplemented by finitely many
lower-level Jacobians chosen to compensate for new places where integrality
or determinant-unit conditions fail.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

namespace Stage

variable {I : Type} {s : Stage} {J : Finset s.K}

/-- Given states `σ` at the source list, the functions `g j`
interpolate at the states and repeat state `a` at infinity. -/
def AtStates (σ : J → Bool) (a : Bool) (g : J → s.K → s.K) : Prop :=
  (∀ j, Specializes (some (state (σ j))) (g j) j) ∧
  (∀ j, σ j = a → Specializes none (g j) j)

/-- At this parameter, the pullbacks (`d` times target Jacobians) include
`g j t / (t − state)`; this corresponds to extending each chart by the
last slot `t − state`. We ask (JT) at the extended tuple `(y,t)` on the
resulting target list enlarged by any finite selection from `Z`. -/
def SwitchTo (x : I → s.K) (σ : J → Bool) (g : J → s.K → s.K) (t : s.K) : Prop :=
  ∃ (y : I → s.K) (d : s.K) (Z : Set s.K), d ≠ 0 ∧ Pays x t (extend y t) d Z ∧
    ∀ L : Finset s.K, ↑L ⊆ Z → ∃ T : Finset s.K,
      L ⊆ T ∧ (∀ j, ∃ z ∈ T, d * z = g j t / (t - state (σ j))) ∧
      Good (extend y t) T

/-- Switch principle. -/
def CanSwitch (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] {x : I → s.K} {J : Finset s.K}, (∀ j ∈ J, j ≠ 0) →
    ∀ σ : J → Bool,
      (∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) →
      Good x J

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_GeneratedJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Induction statement for a multiset `M`. A finite list of expressions
(allowing repeats, indexed by `A`) covers the test set `J`. -/
def At (s : Stage) (M : Multiset ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {x : I → s.K}, AlgebraicIndependent ℚ x →
    ∀ {A : Type} [Fintype A] (w : A → s.K) (c : A → Multiset ℕ),
      (∀ i, Generated x (w i) (c i)) → M = ∑ i, c i →
      ∀ J, (∀ j ∈ J, ∃ i, w i = j) → Good x J

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {s : Stage} {x z : I → s.K} {d : s.K} {n : ℕ}

/-- Source expression `j` requesting the state `σ` at a switch, with `l`
its costs after removal. -/
def Request (x z : I → s.K) (d : s.K) (σ : Bool) (j : s.K) (l : Multiset ℕ) : Prop :=
  ∃ j', Generated (if σ then z else x) j' l ∧ j = (if σ then d else 1) * j'

@[expose] def HasInterpolation (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    {x z : I → s.K} {d : s.K} {n : ℕ},
      AlgebraicIndependent ℚ x → Move x z d n → Interpolation x z d n

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section

def loc (x : s.K) (i) (v : Place (s.F i)) :=
  Real.log (v.abv (s.ev x i))

def Menu.Active (c : s.ι → Error) (i) (v : Place (s.F i)) : Prop :=
  ArithmeticJacobian.step v ≤ c i v.base ∨ ∃ t ∈ m.tests, ArithmeticJacobian.step v ≤ |loc t i v|

end

end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_LocalParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Local constraints and signed-distance cost. -/
structure Parameter (S : Finset (Place K)) (w : Place K) (τ : Place K → Bool)
    (q : Place K → ℝ) (loss : ℝ) (t : K) : Prop where
  integral (v : Place K) (hv : ¬ v.IsInf) : v.abv t ≤ 1
  avoids (a : Bool) : t - state a ≠ 0
  close (v : Place K) (hv : v ∈ S) (hne : v ≠ w) :
    v.abv (t - state (τ v)) ≤ exp (-q v)
  closeInfinity : w.abv t⁻¹ ≤ exp (-q w)
  cost : ∑ v ∈ S, v.weight * log (v.abv (t - state (τ v))) ≤ loss

variable {S : Finset (Place K)} {w : Place K} {q : Place K → ℝ}

structure Radii (S : Finset (Place K)) (w : Place K)
    (q : Place K → ℝ) (A : ℝ) (R : Place K → ℝ) : Prop where
  support : ∀ v ∉ S, R v = 0
  small : ∀ v ∈ S, v ≠ w → R v ≤ -q v
  large : q w ≤ R w
  cost : ∑ v ∈ S, v.weight * R v = A
  costPos : w.weight * R w ≤
    A + (∑ v ∈ S, v.weight * q v) + ∑ v ∈ S, v.weight * ArithmeticJacobian.step v
  attained : ∀ v : Place K, ¬ v.IsInf → ∃ a, v.abv a = exp (R v)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SpecializationPrecision
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Affordable precision: cost `O(H)` when summed over `S`. -/
structure Precision (S : ∀ i, Finset (Place (s.F i)))
    (q : ∀ i, Place (s.F i) → ℝ) : Prop where
  nonneg : ∀ i v, 0 ≤ q i v
  small : ∃ C : ℝ, ∀ᶠ i in s.u, ∑ v ∈ S i, v.weight * q i v ≤ C * s.H i

open Polynomial

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_LimitingCount
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    (B : ι → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)]
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    [∀ i, Algebra (B i) (N i)]
    {φ : F →+* Ultrafield u N}

local notation "Z" => Σ i, Place (N i)

@[expose] def under (z : (Z)) : Place (B z.1) :=
  z.2.comap (algebraMap (B z.1) _)

@[expose] def InBase (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ X : ∀ i, B i,
    Ultrafield.mk (fun i => algebraMap (B i) (N i) (X i)) = φ (σ x)

variable (ℓ : ArithmeticLimit u h N φ)

open scoped Classical in
def stepLimit (σ : K →+* F) (v : ℓ.V) : ℝ :=
  if ∃ x ≠ 0, ℓ.G.abs v (σ x) ≠ 1 then
    limUnder (ℓ.spot v) (fun z => ArithmeticJacobian.step (under B z) / ℓ.scl z)
  else 0

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_MarkedPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes, relative version

A finite list of tests in N dictates where a marker in the
base field B must have valuation exactly one (in B). These bad
primes have total price bounded using only the **relative**
degree and the heights. An inhomogeneous approximation supplies
the marker; we pay one field loss in B in its height.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry Filter Module Function Real
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {N I : Type} [Field N] [NumberField N]

variable (B : Type) [Field B] [NumberField B] [Algebra B N]

@[expose] def Marks (r : B) (x : I → N) : Prop :=
  ∀ (w : Place N) (i : I), x i ≠ 0 → w.abv (x i) ≠ 1 →
    ArithmeticJacobian.step (w.comap (algebraMap B N)) ≠ 0 →
    log ((w.comap (algebraMap B N)).abv r) = -ArithmeticJacobian.step (w.comap (algebraMap B N))

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_ConjugateSequences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witness: packing up the conjugate sequences

`Witness` specifies an enlargement E of the function field K,
inside an ultraproduct of number fields N, with marker `t`.
A finite group acts; on its invariant field, evaluation lands
in the ultraproduct of base fields.

We build it for a finite family of functions at a given evaluation.
See `exists_witness` at the end of the file.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (tests IsEval)

section

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]
  (B : ι → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)] [∀ i, Algebra (B i) (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  [algN : ∀ i, Algebra (B i) (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →ₐ[B i] N i
  r : ∀ i, B i
  marks (i) : Marks (B i) (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  baseSeq : InBase B φ (algebraMap L E)
  t : L
  marker : Ultrafield.mk (fun i => algebraMap (B i) (N i) (r i)) = φ (algebraMap L E t)

namespace Witness
attribute [instance] fieldN nfN algN group fin fieldE charE fgE act fieldL charL alg finite

end Witness

end -- public

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_GlobalRamification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global cost computation

Assume failure of the arithmetic inequality, and choose bad selectors
of charts. To each conjugate copy of the function field we associate
a cost function on spots, with *negative* integral.

The cost is minus log of the Jacobian, plus a price which accounts
for relative ramification and nonunit coordinates, truncated at primes not
marked. The truncation ensures density domination for transfer to the
measure on spots. The local computation will show that these very costs
work at every spot.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (penalty income)
open Filter Module Function OAI.NumberTheory.Transcendence.Arith

section Stage

variable {K I A : Type} [Field K] [NumberField K]
  {B : Type} [Field B] [NumberField B] [Algebra B K]

@[expose] def price (v : Place K) (r : B) (x : I → K) : ℝ :=
  min (localCharge B v + penalty v x) |Real.log (v.abv (algebraMap B K r))|

def net (r : B) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))

end Stage

namespace Witness

open _root_.MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  {B : ι → Type} [∀ i, Field (B i)] [∀ i, NumberField (B i)] [∀ i, Algebra (B i) (F i)]
  (W : Witness B u eval H x)

abbrev Site := Σ i, Place (W.N i)

variable [∀ i, NumberField (F i)]

@[expose] def down (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1).toRingHom

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

/-- Limit of normalized prices for a fixed tuple. -/
@[expose] def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.down g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

def expense (z : W.Site) : ℝ :=
  net (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.down g z)

end Witness

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_LocalRamification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local computation at a spot

Apply the local dlog determinant estimates to conjugate copies
in a GVF limit. Crucially, we use the *actual* step at an arithmetic
place to upgrade a strict determinant estimate for units to a
ramification bound; and invariance of the determinant is used to
round on the right value group (of F rather than N).

* When `stepLimit = 0` this is the fully logarithmic case.
* When `stepLimit > 0` and we are over unmarked primes, use étaleness
  (via unit tests).
* When `stepLimit > 0` and we are over marked primes, there is an
  invariant uniformizer (given by the marker). This is where
  `det_discrete` applies.

In all cases we get the bound charged by the limit price;
see `Witness.spot_bound`.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open Filter Topology OAI.NumberTheory.Transcendence.Arith

open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian hiding Witness price

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  {B : ι → Type} [∀ i, Field (B i)] [∀ i, NumberField (B i)] [∀ i, Algebra (B i) (F i)]
  (W : Witness B u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

local notation "w" => GloballyValuedField.abs (ArithmeticLimit.G ℓ) v
local notation "embL" => algebraMap (Witness.L W) (Witness.E W)
local notation "τv" => stepLimit B ℓ embL v

@[expose] def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τv = 0 ∨ w (embL z) = 1) → w (embL (d z / z)) ≤ 1}

def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → w (tests (fun g j => W.θ g (x j)) a) = 1

def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (algebraMap (B z.1) _ (W.r z.1))) = -step (under B z)

end Witness

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end
end


