-- Prove2me | Definitions.hex_13.hex_84.Def_OAIQ844VE072
-- name    : OAIQ844VE072
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:13:47.075489+00:00
-- url     : https://prove2.me/theorems/138428bd-6538-5b48-a759-0fac9b1562de
-- title:
--   Definitions bundle OAIQ844VE072 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 456 declarations of OpenAI's Lean: 107 definitions, 2 inductive types or structures, 49 instances and 298 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.Found`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.expansion`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_596`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_611`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_648`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_653`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_706`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_434`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_86`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_87`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_89`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_90`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_91`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_94`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_17`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_1645_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_2270_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_2270_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec56481_2270_1_71`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.ec99356_1262_1_329` and 69 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_GrowthComparison`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_Dictionary`, `EffectiveVojta_Obstruction_AmplifiedAgreement`, `EffectiveVojta_Obstruction_AsymptoticEstimates`, `EffectiveVojta_Obstruction_ColumnRestrictions`, `EffectiveVojta_Obstruction_CongruenceCost`, `EffectiveVojta_Obstruction_CongruentLabels`, `EffectiveVojta_Obstruction_FullProbeCertificate`, `EffectiveVojta_Obstruction_ObstructionOfNetworks`, `EffectiveVojta_Obstruction_ProbeBounds`, `EffectiveVojta_Obstruction_ProbeCongruences`, `EffectiveVojta_Obstruction_ProbeDimensions`, `EffectiveVojta_Obstruction_ProbeScales`, `EffectiveVojta_Obstruction_SimulationPrimes`, `EffectiveVojta_Obstruction_TaylorProbes`, `EffectiveVojta_Obstruction_TaylorTranslation`, `EffectiveVojta_Transfer_Determinant`, `EffectiveVojta_Transfer_DominatingDensity`, `EffectiveVojta_Transfer_JetTransfer`, `EffectiveVojta_Transfer_LimitFields`, `EffectiveVojta_Transfer_LimitingGloballyValuedField`, `EffectiveVojta_Transfer_LogDerivatives`, `EffectiveVojta_Transfer_PolynomialRelations`, `EffectiveVojta_Transfer_TensorValuation`, `ExtendedRiemannHypothesis_Price_FlexTopology`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_AlgHeight_Mv`, `Transcendence_Arith_AlgHeight_Operations`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Det`, `Transcendence_Arith_Gauge_Exact`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Defs`, `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Eff_Data`, `Transcendence_Eff_ModuleDefs`, `Transcendence_Eff_QuotDefs`, `Transcendence_Fields_Kaehler`, `Transcendence_Geo_Cx_Actions`, `Transcendence_Geo_Cx_Fiber`, `Transcendence_Geo_Cx_Ops`, `Transcendence_Geo_Cx_Shift`, `Transcendence_Geo_Deligne_SnPair`, `Transcendence_Geo_Limit_BasicFacts`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Limit_Rings`, `Transcendence_Geo_ModSh_Fallback`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_SectionCoordinates`, `Transcendence_Geo_Topos_Linear`, `Transcendence_Geo_Topos_Push`, `Vojta_Geometry_AlgebraicPoint_FieldOfDefinition`, `Vojta_Geometry_ArithmeticJacobian_ConjugateTensor`, `Vojta_Geometry_ArithmeticJacobian_LocalDeterminant`, `Vojta_Geometry_ArithmeticJacobian_MarkedPrimes`, `Vojta_Geometry_Boundary_ChartBounds`, `Vojta_Geometry_Foliation_AlgebraicityCriterion`, `Vojta_Geometry_Foliation_SlopeTransfer`, `Vojta_Geometry_Jacobian_IntegerProbes`, `Vojta_Geometry_Jacobian_PowerSplitting`, `Vojta_Geometry_LogDifferential_Basic`, `Vojta_Geometry_Slope_Admissibility`, `Vojta_Geometry_Slope_JacobianEnvelope`, `Vojta_Geometry_Slope_PositivePart`, `Vojta_Geometry_Slope_QuotientSeminorm`, `Vojta_Geometry_Slope_TangentMetric`, `Vojta_Geometry_Slope_TangentSlopeBound`, `Vojta_Geometry_Slope_TangentSlopeCriterion`, `Vojta_Geometry_Slope_TangentTensorBound`, `Vojta_Geometry_Slope_TensorReduction`, `Vojta_Geometry_Slope_TensorSlopeBound`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE018`, `OAIQ844VE019`, `OAIQ844VE020`, `OAIQ844VE021`, `OAIQ844VE022`, `OAIQ844VE023`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE036`, `OAIQ844VE039`, `OAIQ844VE040`, `OAIQ844VE041` and `OAIQ844VE042` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE098`, `OAIQ844VE099` and `OAIQ844VE100`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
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
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_31.hex_b1.Def_OAIQ844VE018
import Definitions.hex_d9.hex_1f.Def_OAIQ844VE019
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
import Definitions.hex_e3.hex_d3.Def_OAIQ844VE021
import Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_1d.hex_8d.Def_OAIQ844VE039
import Definitions.hex_7f.hex_7a.Def_OAIQ844VE040
import Definitions.hex_ce.hex_6f.Def_OAIQ844VE041
import Definitions.hex_f3.hex_08.Def_OAIQ844VE042

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GrowthComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth comparisons and standard part

For a nonnegative scale `H`, `Modest H x` means `x = O(H)`, `Little H x`
means `x = o(H)`, and `Minor H x` means `x ≤ o(H)`. `Limited` and `Tiny`
specialize boundedness and infinitesimality to scale one. `Unlimited x`
requires `x` to exceed every standard natural number.

The standard part `st x` defaults to zero outside the limited elements.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ArchimedeanClass

variable {K : Type*}

variable [Field K] [LinearOrder K]

variable [IsStrictOrderedRing K]

variable {H H' x y z : K}
variable {ι : Type*} {s : Finset ι} {f : ι → K}

lemma tiny_iff_mk : Tiny x ↔ 0 < mk x := by
  rw [Tiny, little_iff_mk zero_lt_one, mk_one]

lemma little_iff_tiny_div (hH : 0 < H) : Little H x ↔ Tiny (x / H) := by
  simp only [Tiny, Little, abs_div, abs_of_pos hH, ← mul_div_assoc, div_le_iff₀ hH, one_mul]

lemma Unlimited.tiny_inv (h : Unlimited x) : Tiny x⁻¹ := by
  simp only [Tiny, Little, abs_of_pos (inv_pos.mpr h.pos), ← div_eq_mul_inv, div_le_iff₀ h.pos, one_mul]
  exact fun n => (h n).le

/-! ## Modest -/


/-! ## Limited -/


/-! ## One-sided little-o -/

/-! ## Two-sided little-o -/

namespace Little

lemma tiny_div (hx : Little H x) : Tiny (x / H) := by
  rcases hx.nonneg.eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero zero_le_one
  · exact (little_iff_tiny_div h).mp hx

end Little

lemma Little.limited (hx : Tiny x) : Limited x := modest_one_iff.mp hx.modest

lemma Modest.mul_tiny (hx : Modest H x) (hy : Tiny y) (hH : 0 ≤ H) : Little H (x * y) := by
  rcases hH.eq_or_lt with h | h
  · obtain ⟨n, hn⟩ := hx
    rw [← h, mul_zero, abs_nonpos_iff] at hn
    rw [hn, zero_mul]
    exact Little.zero hH
  · apply (little_iff_tiny_div h).mpr
    rw [mul_div_right_comm]
    exact hx.limited_div.mul_little hy

/-! ## Standard part -/

lemma Limited.st_eq_zero_iff (h : Limited x) : st x = 0 ↔ Tiny x := by
  rw [st, stdPart_eq_zero, tiny_iff_mk, lt_iff_le_and_ne, and_iff_right h.mk_nonneg, ne_comm]

lemma Little.st_eq_zero (h : Tiny x) : st x = 0 := h.limited.st_eq_zero_iff.mpr h

lemma limited_inv_of_st_ne (hx : st x ≠ 0) : Limited x⁻¹ :=
  limited_of_st_ne (by rwa [st_inv, ne_eq, inv_eq_zero])


lemma Limited.st_le_iff (hx : Limited x) (hy : Limited y) :
    st x ≤ st y ↔ Minor 1 (x - y) := by
  rcases le_total x y with h | h
  · exact iff_of_true (hx.st_le hy h) (.of_nonpos zero_le_one (sub_nonpos.mpr h))
  · rw [← sub_nonpos, ← hx.st_sub hy,
        (show st (x - y) ≤ 0 ↔ st (x - y) = 0 from
          ⟨fun e => e.antisymm (st_nonneg (sub_nonneg.mpr h)), Eq.le⟩), (hx.sub hy).st_eq_zero_iff]
    exact ⟨Little.minor, fun e => e.little (sub_nonneg.mpr h)⟩

lemma Modest.st_div_le_iff (hx : Modest H x) (hy : Modest H y) (hH : 0 < H) :
    st (x / H) ≤ st (y / H) ↔ Minor H (x - y) := by
  rw [hx.limited_div.st_le_iff hy.limited_div, ← sub_div]
  simp only [Minor, ← mul_div_assoc, div_le_iff₀ hH, one_mul]


lemma Modest.st_div_nonpos_iff (hx : Modest H x) (hH : 0 < H) :
    st (x / H) ≤ 0 ↔ Minor H x := by
  simpa only [zero_div, st_zero, sub_zero] using hx.st_div_le_iff .zero hH

lemma Little.st_div_eq_zero (hx : Little H x) : st (x / H) = 0 :=
  hx.tiny_div.st_eq_zero

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic on the internal numerical sorts

`M.Basic` supplies an ordered semiring of internal naturals, an ordered ring of
internal integers and ordered fields of internal rationals and reals. It also
records logarithm and exponential laws. For an additional field sort `A`,
`M.FieldLaws A` supplies the field laws and `(M.oRat A).toAlgebra` gives the
algebra over the internal rationals.

For transfer to a standard context, express formulas using the basic operations
on the sorts. The bundled structures need not agree definitionally with the
standard ones. In particular, use `nsmul_eq_mul`, `M.ofInt_intCast` and
`M.ofRat_ratCast` to express external scalar operations internally.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

/-! ## Classes -/

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

/-! ## Installing algebraic structure -/

variable [M.Basic]

@[reducible] instance instLinearOrderZ : LinearOrder M.Z := inferInstance
instance instIsStrictOrderedRingZ : IsStrictOrderedRing M.Z := inferInstance
@[reducible] instance instLinearOrderQ : LinearOrder M.Q := inferInstance
instance instIsStrictOrderedRingQ : IsStrictOrderedRing M.Q := inferInstance

instance instCanonicallyOrderedAddN : CanonicallyOrderedAdd M.N where
  exists_add_of_le := Basic.n_add _ _
  le_add_self _ y := le_add_of_nonneg_left (Basic.n_nonneg y)
  le_self_add _ y := le_add_of_nonneg_right (Basic.n_nonneg y)

/-! ## Internal casts and towers -/

instance instAlgebraQR : Algebra M.Q M.R := (M.oRat _).toAlgebra

variable {A}

/-! ## Standard naturals -/

/-! ## Logarithms -/

theorem exp_nat_mul (x : M.R) (n : ℕ) : M.exp (n * x) = (M.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, M.exp_add, ih, pow_succ]

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instModTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instPowTyNatOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_ratCast _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch

noncomputable section

universe u

variable {C : Type u} (dict : ℕ → Label C) (c : C)

namespace Dictionary

abbrev Found (ℓ : Label C) := dict ℓ.key = ℓ

theorem at_found {A : Fam C} (ha : Found dict (.sort A)) :
    atSort dict A.key = A :=
  congrArg family ha

theorem inj (A : Fam C) (ha : Found dict (.sort A)) :
    Function.Injective (put dict c A) := by
  have h : ∃ f : A c → Domain dict c, Function.Injective f := by
    rw [← at_found dict ha]
    exact ⟨fun x => ⟨_, x⟩, by simp [Function.Injective]⟩
  rw [put, dite_eq_left h]
  exact h.choose_spec

theorem read_put {A : Fam C} (ha : Found dict (.sort A)) (x : A c) :
    read dict c A (put dict c A x) = x :=
  letI := A.nonempty c
  Function.leftInverse_invFun (inj dict c A ha) x

theorem un {A : Fam C} (ha : Found dict (.sort A)) (x : Domain dict c) :
    (world dict c).un A.key x = put dict c A (read dict c A x) :=
  congrArg (fun B => put dict c B (read dict c B x)) (at_found dict ha)

theorem con {A : Fam C} {t : Tag} {f : ∀ c, A c} (h : Found dict (.sym A t f)) :
    (world dict c).con (Nat.pair A.key t.key) = put dict c A (f c) :=
  congrArg (eval dict c) h

theorem bin {A B : Fam C} (ha : Found dict (.sort A)) (hb : Found dict (.sort B)) :
    (world dict c).bin (Nat.pair A.key B.key) = apply dict c A B := by
  unfold world
  simp only [Nat.unpair_pair, at_found dict ha, at_found dict hb]

def expansion : Worldward (dict ∘ Label.key) (std c) (world dict c) where
  enc := put dict c
  inj := inj dict c
  onto A ha := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨put dict c A x, ?_⟩
      erw [un dict c ha, read_put dict c ha]
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (un dict c ha x).symm⟩
  fn A t f ha hf := by
    rw [con dict c hf, un dict c ha, read_put dict c ha]
    rfl
  app A B ha hb hab g x := by
    erw [bin dict c ha hb, apply, read_put dict c hab, read_put dict c ha,
      un dict c hb, read_put dict c hb]
    rfl
  truth hp x := Iff.of_eq (read_put dict c hp x).symm

end Dictionary

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AmplifiedAgreement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the agreement

An elementary truncated binomial argument (paper eq. probes:amplify).
We have polynomials congruent through some weight `r`. We want
representatives agreeing much deeper, while preserving the disparity in degrees.
The idea is to take the power of the high-degree polynomial exactly. Then the binomial
expansion of this power, using the low-degree polynomial and a correction, can be
truncated at a small cost per power.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {R : Type*} [CommRing R]

variable {σ : Type*}

/-- Extra degree of the correction is charged only `cut` times. -/
theorem deg_patchPower (T : ℕ) (cut : ℝ) {a extra : ℝ} (he : 0 ≤ extra)
    {w : σ → ℝ} {f g : MvPolynomial σ R} (hf : Deg w a f) (hg : Deg w (a + extra) g) :
    Deg w (T * a + cut * extra) (patchPower T cut f g) := by
  refine Deg.sum fun m hm ↦ ?_
  split
  next h =>
    rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul (T.choose m)]
    have hgf := hg.sub (hf.mono (le_add_of_nonneg_right he))
    refine Deg.smul (((hgf.pow m).mul (hf.pow (T - m))).mono ?_) (T.choose m)
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    linear_combination extra * h
  · exact Deg.zero

/-- Agreement with the genuine power up to depth growing like `cut`, since the `m`-th
correction is divisible by `(g - f) ^ m`. -/
theorem jet_patchPower (T : ℕ) {p s : ℕ} [Fact p.Prime]
    {cut r : ℝ} (hc : 0 ≤ cut) (hr : 0 ≤ r)
    {z : σ → W p s R} {f g : WP σ s R} (h : Jet z r f g) :
    Jet z (cut * r) (patchPower T cut f g) (g ^ T) := by
  have hpow := add_pow (g - f) f T
  rw [sub_add_cancel] at hpow
  rw [hpow]
  refine Jet.sum fun m _ ↦ ?_
  split
  · exact Jet.refl _
  next hmc =>
    have hm := lt_of_not_ge hmc
    have hm0 : 0 < m := Nat.cast_pos.mp (hc.trans_lt hm)
    have hmz : Jet z (cut * r) ((g - f) ^ m) 0 := by
      rw [Jet, sub_zero, map_pow]
      exact (h.symm.high.pow hm0).mono (mul_le_mul_of_nonneg_right hm.le hr)
    simpa only [zero_mul] using
      ((hmz.mul_right (f ^ (T - m))).mul_right (T.choose m)).symm

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

theorem ec4604_2031_1_38 :
    ∀ (m : Nat) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2031_1_21 m) → @LE.le.{0} Real Real.instLE (ec4604_2031_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_21 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_21 m)

theorem ec4604_2031_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec4604_2031_1_110 ec4604_2031_1_32) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec4604_2031_1_32) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec4604_2031_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4604_2031_1_110 ec4604_2031_1_32 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec4604_2880_1_52 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec4604_2880_1_219 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec4604_4909_1_21 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ColumnRestrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changes of columns preserving a probe certificate

We restrict the target probes to a common subset of columns. At each helper
we can produce the same number of columns using arbitrary linear combinations
common to both probes. This allows the helper probes to simulate Taylor expansions
at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Certificate stability under changing columns, expressed before reduction by
a ring homomorphism. -/
theorem cert_columns {σ I Alt Row Col Col' R K : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Col']
    [Semiring R] [Field K] {p s : ℕ} [Fact p.Prime]
    (reduce : R →+* K)
    {z : I → σ → OAI.NumberTheory.ABC.Witt.W p s K} {first : Alt} {target : I} {degree radius : ℝ}
    {S : I → Alt → Matrix Row Col R} {S' : I → Alt → Matrix Row Col' R}
    (j : Col' → Col) (hj : Function.Injective j)
    (ht : ∀ a, S' target a = (S target a).submatrix id j)
    (hm : ∀ i ≠ target, ∃ m : Matrix Col Col' R, ∀ a, S' i a = S i a * m)
    (hc : HasCert z (fun i a ↦ (S i a).map reduce) first target degree radius) :
    HasCert z (fun i a ↦ (S' i a).map reduce) first target degree radius := by
  obtain ⟨G, deg, agree, one⟩ := hc
  refine ⟨G.submatrix j id, fun c r ↦ deg (j c) r, ?_, ?_⟩
  · intro i a c c'
    by_cases hi : i = target
    · subst i
      simp only [ht]
      exact agree target a (j c) (j c')
    obtain ⟨m, hm⟩ := hm i hi
    simp only [hm, Matrix.map_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    conv => arg 4; rw [Matrix.mul_apply]
    exact Jet.sum fun d _ ↦ (agree i a (j c) d).mul_right _
  · intro c c'
    simp only [ht]
    refine (one (j c) (j c')).trans (Jet.of_eq ?_)
    simp only [Matrix.one_apply, hj.eq_iff]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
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

section

variable [Laws P] {f g : P → ℝ}

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

end

/-! ## Local seminorms -/

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

variable {α : AbsoluteValue L ℝ}

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

end IsGauge

end

/-! ## Change of basis -/

/-! ## Monotonicity -/

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local pullback and transfer for marked tensors

A marked tensor of length `m` is a stack, indexed by the marked position, of
tensor products with `m - 1` copies of `U` and one copy of `C`. Local pullback
bounds its price even when `U` vanishes. Congruence transfer lets us vary `C`,
provided the total height of the copies of `U` is small. This last requirement
is important because `m` can grow exponentially in the governing parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Real (exp log)

variable {K X : Type} [Field K] [Finite X]
variable {L : Layout Plane X} {M : Plane}

/-- If the distinguished factor can optionally be pulled from `U`,
controlled locally at `M`, pay for just `m` copies of `U`. -/
lemma markedTensor_pull
    (H : ColdPrice K) (m : ℕ) (U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = U (f (false, x)))
    (hC : ∀ x, C x = U (f (true, x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ m • H.val L U := by
  by_cases hu : U = 0
  · have : markedTensor m U C = 0 := by
      funext ⟨k, x⟩
      rw [markedTensor_eq_mul_prod_erase, hC, hu, Pi.zero_apply, zero_mul, Pi.zero_apply]
    rw [this, H.val_zero]
    exact bot_le
  rw [H.val_eq_real _ hu, ← WithBot.coe_nsmul, nsmul_eq_mul]
  exact markedTensor_price_le H m L M U U C f hf hU hC

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

@[reducible] noncomputable def ec26791_4046_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4046_1_10

theorem ec26791_4046_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_4046_1_36 ec26791_4046_1_12) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_4046_1_12) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_4046_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_4046_1_36 ec26791_4046_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_278 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99356_1262_1_270 L)

@[reducible] noncomputable def ec99356_1262_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99356_1262_1_293

@[reducible] noncomputable def ec99356_1262_1_310 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_307

@[reducible] noncomputable def ec99356_1262_1_311 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_307

@[reducible] noncomputable def ec99356_1262_1_316 :
    Nat :=
  ec99356_1262_1_311 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_322 :
    Nat :=
  ec99356_1262_1_310 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_326 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_11

@[reducible] noncomputable def ec99356_1262_1_329 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_11

theorem ec99356_1262_1_343 :
    ∀ (L : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec99356_1262_1_330 L))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99356_1262_1_330 L))) (ec99356_1262_1_330 L)) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99356_1262_1_330 L)

theorem ec99356_1262_1_345 :
    ∀ (L : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99356_1262_1_330 L))) (ec99356_1262_1_330 L) :=
  fun (L : Real) ↦ (ec99356_1262_1_343 L).2

@[reducible] noncomputable def ec99356_1262_1_346 :
    Nat :=
  Nat.mul (nat_lit 10) ec99356_1262_1_329

@[reducible] noncomputable def ec99356_1262_1_347 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_57

@[reducible] noncomputable def ec99356_1262_1_348 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_1262_1_326

@[reducible] noncomputable def ec99356_1262_1_349 :
    Nat :=
  Nat.mul (nat_lit 70) ec99356_1262_1_326

@[reducible] noncomputable def ec99356_1262_1_351 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_57

@[reducible] noncomputable def ec99356_1262_1_359 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_98

@[reducible] noncomputable def ec99356_1262_1_364 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_98

@[reducible] noncomputable def ec99356_1262_1_367 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2789)) ec99356_1262_1_348

@[reducible] noncomputable def ec99356_1262_1_369 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_148

@[reducible] noncomputable def ec99356_1262_1_370 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_148

@[reducible] noncomputable def ec99356_1262_1_371 :
    Nat :=
  Nat.mul (nat_lit 1) ec99356_1262_1_364

@[reducible] noncomputable def ec99356_1262_1_373 :
    Nat :=
  Nat.mul (nat_lit 100) ec99356_1262_1_359

theorem ec99356_1262_1_375 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) ec99356_1262_1_50 (ec99356_1262_1_333 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)

theorem ec99356_1262_1_377 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_50 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)

theorem ec99356_1262_1_378 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_50 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)

@[reducible] noncomputable def ec99356_1262_1_379 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_220

@[reducible] noncomputable def ec99356_1262_1_381 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_220

theorem ec99356_1262_1_382 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_376 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_376 L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_376 L) (Nat.add k l) Bool.true :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_376 L)

@[reducible] noncomputable def ec99356_1262_1_388 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_248

@[reducible] noncomputable def ec99356_1262_1_390 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_248

@[reducible] noncomputable def ec99356_1262_1_391 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_265

@[reducible] noncomputable def ec99356_1262_1_393 :
    Nat :=
  Nat.mul (nat_lit 6) ec99356_1262_1_390

@[reducible] noncomputable def ec99356_1262_1_395 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_265

@[reducible] noncomputable def ec99356_1262_1_403 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_276

@[reducible] noncomputable def ec99356_1262_1_405 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_276

@[reducible] noncomputable def ec99356_1262_1_407 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_284

@[reducible] noncomputable def ec99356_1262_1_409 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_284

@[reducible] noncomputable def ec99356_1262_1_415 :
    Nat :=
  ec99356_1262_1_311 ec99356_1262_1_295

@[reducible] noncomputable def ec99356_1262_1_417 :
    Nat :=
  ec99356_1262_1_310 ec99356_1262_1_295

@[reducible] noncomputable def ec99356_1262_1_424 :
    Nat :=
  Nat.mul (nat_lit 3) ec99356_1262_1_415

theorem ec99356_1262_1_450 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_92 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)

theorem ec99356_1262_1_452 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_85 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)

theorem ec99356_1262_1_453 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) ec99356_1262_1_92 (ec99356_1262_1_429 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)

theorem ec99356_1262_1_456 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_92 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)

theorem ec99356_1262_1_457 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) ec99356_1262_1_85 (ec99356_1262_1_427 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)

theorem ec99356_1262_1_460 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_85 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)

theorem ec99356_1262_1_464 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1048584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1048584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1048584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)

theorem ec99356_1262_1_465 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)

theorem ec99356_1262_1_472 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_461 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_461 L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_461 L) (Nat.add k l) Bool.true :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_461 L)

theorem ec99356_1262_1_480 :
    ∀ (L : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99356_1262_1_330 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 6) L)) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99356_1262_1_330 L) L Bool.false (nat_lit 6) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99356_1262_1_281 L Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 6)))

theorem ec99356_1262_1_485 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_88 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)

theorem ec99356_1262_1_486 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_88 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)

theorem ec99356_1262_1_487 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)

theorem ec99356_1262_1_488 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) ec99356_1262_1_88 (ec99356_1262_1_434 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L)

theorem ec99356_1262_1_490 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_489 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_489 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_489 L)

@[reducible] noncomputable def ec99356_1262_1_491 :
    Nat :=
  Nat.add ec99356_1262_1_381 ec99356_1262_1_316

theorem ec99356_1262_1_492 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) ec99356_1262_1_82 (ec99356_1262_1_436 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)

theorem ec99356_1262_1_493 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)

theorem ec99356_1262_1_495 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_82 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)

theorem ec99356_1262_1_496 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5505028) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5505028) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5505028) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_82 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)

@[reducible] noncomputable def ec99356_1262_1_497 :
    Nat :=
  Nat.add ec99356_1262_1_373 ec99356_1262_1_349

@[reducible] noncomputable def ec99356_1262_1_498 :
    Nat :=
  Nat.add ec99356_1262_1_322 ec99356_1262_1_388

theorem ec99356_1262_1_499 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_494 L)

@[reducible] noncomputable def ec99356_1262_1_500 :
    Nat :=
  Nat.add ec99356_1262_1_346 ec99356_1262_1_369

theorem ec99356_1262_1_501 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_494 L) (Nat.add k l) Bool.true :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_494 L)

@[reducible] noncomputable def ec99356_1262_1_502 :
    Nat :=
  ec99356_1262_1_0 ec99356_1262_1_491

@[reducible] noncomputable def ec99356_1262_1_503 :
    Nat :=
  ec99356_1262_1_0 ec99356_1262_1_498

@[reducible] noncomputable def ec99356_1262_1_504 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99356_1262_1_497

@[reducible] noncomputable def ec99356_1262_1_505 :
    Nat :=
  ec99356_1262_1_0 ec99356_1262_1_500

@[reducible] noncomputable def ec99356_1262_1_507 :
    Nat :=
  Nat.add ec99356_1262_1_395 ec99356_1262_1_351

@[reducible] noncomputable def ec99356_1262_1_508 :
    Nat :=
  Nat.add ec99356_1262_1_379 ec99356_1262_1_371

@[reducible] noncomputable def ec99356_1262_1_509 :
    Nat :=
  Nat.add ec99356_1262_1_370 ec99356_1262_1_388

@[reducible] noncomputable def ec99356_1262_1_510 :
    Nat :=
  ec99356_1262_1_9 ec99356_1262_1_507

@[reducible] noncomputable def ec99356_1262_1_514 :
    Nat :=
  Nat.add ec99356_1262_1_347 ec99356_1262_1_407

@[reducible] noncomputable def ec99356_1262_1_515 :
    Nat :=
  ec99356_1262_1_0 ec99356_1262_1_509

@[reducible] noncomputable def ec99356_1262_1_516 :
    Nat :=
  ec99356_1262_1_9 ec99356_1262_1_514

theorem ec99356_1262_1_519 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_89 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)

theorem ec99356_1262_1_520 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)

theorem ec99356_1262_1_521 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_89 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)

@[reducible] noncomputable def ec99356_1262_1_522 :
    Nat :=
  Nat.add ec99356_1262_1_403 ec99356_1262_1_391

theorem ec99356_1262_1_523 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) ec99356_1262_1_89 (ec99356_1262_1_511 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L)

@[reducible] noncomputable def ec99356_1262_1_524 :
    Nat :=
  Nat.add ec99356_1262_1_393 ec99356_1262_1_405

theorem ec99356_1262_1_525 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_518 L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_518 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_518 L)

@[reducible] noncomputable def ec99356_1262_1_526 :
    Nat :=
  ec99356_1262_1_9 ec99356_1262_1_524

@[reducible] noncomputable def ec99356_1262_1_527 :
    Nat :=
  ec99356_1262_1_9 ec99356_1262_1_522

theorem ec99356_1262_1_528 :
    ∀ (L : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_387 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_360 L)) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99356_1262_1_387 L) (ec99356_1262_1_360 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99356_1262_1_209 L) ec99356_1262_1_59)

@[reducible] noncomputable def ec99356_1262_1_532 :
    Nat :=
  Nat.add ec99356_1262_1_409 ec99356_1262_1_424

theorem ec99356_1262_1_533 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) ec99356_1262_1_24 ec99356_1262_1_206 :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) ec99356_1262_1_24 (ec99356_1262_1_192 L) ec99356_1262_1_206 (ec99356_1262_1_375 L)

@[reducible] noncomputable def ec99356_1262_1_534 :
    Nat :=
  ec99356_1262_1_9 ec99356_1262_1_532

@[reducible] noncomputable def ec99356_1262_1_536 :
    Nat :=
  Nat.add ec99356_1262_1_367 ec99356_1262_1_504

@[reducible] noncomputable def ec99356_1262_1_538 :
    Nat :=
  Nat.add ec99356_1262_1_417 ec99356_1262_1_508

@[reducible] noncomputable def ec99356_1262_1_539 :
    Nat :=
  ec99356_1262_1_0 ec99356_1262_1_538

theorem ec99356_1262_1_544 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L)) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_50 (nat_lit 1)) :=
  fun (L : Real) ↦ ec99356_1262_1_377 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048576)) (ec99356_1262_1_533 L)

theorem ec99356_1262_1_548 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) ec99356_1262_1_60 (ec99356_1262_1_357 L) :=
  fun (L : Real) ↦ ec99356_1262_1_465 L ec99356_1262_1_60 (ec99356_1262_1_192 L) (ec99356_1262_1_357 L) (ec99356_1262_1_453 L)

theorem ec99356_1262_1_549 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) ec99356_1262_1_53 (ec99356_1262_1_353 L) :=
  fun (L : Real) ↦ ec99356_1262_1_464 L ec99356_1262_1_53 (ec99356_1262_1_192 L) (ec99356_1262_1_353 L) (ec99356_1262_1_457 L)

theorem ec99356_1262_1_551 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L)) (ec99356_1262_1_192 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_92 ec99356_1262_1_60) :=
  fun (L : Real) ↦ ec99356_1262_1_456 L ec99356_1262_1_60 (ec99356_1262_1_192 L) (ec99356_1262_1_357 L) (ec99356_1262_1_453 L)

@[reducible] noncomputable def ec99356_1262_1_552 :
    Nat :=
  Nat.add ec99356_1262_1_534 ec99356_1262_1_503

@[reducible] noncomputable def ec99356_1262_1_553 :
    Nat :=
  Nat.add ec99356_1262_1_527 ec99356_1262_1_516

theorem ec99356_1262_1_557 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) ec99356_1262_1_47 (ec99356_1262_1_273 L) :=
  fun (L : Real) ↦ ec99356_1262_1_487 L ec99356_1262_1_47 (ec99356_1262_1_330 L) (ec99356_1262_1_273 L) (ec99356_1262_1_488 L)

@[reducible] noncomputable def ec99356_1262_1_558 :
    Nat :=
  Nat.add ec99356_1262_1_515 ec99356_1262_1_536

theorem ec99356_1262_1_559 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) ec99356_1262_1_63 (ec99356_1262_1_352 L) :=
  fun (L : Real) ↦ ec99356_1262_1_493 L ec99356_1262_1_63 (ec99356_1262_1_270 L) (ec99356_1262_1_352 L) (ec99356_1262_1_492 L)

@[reducible] noncomputable def ec99356_1262_1_560 :
    Nat :=
  Nat.add ec99356_1262_1_502 ec99356_1262_1_539

@[reducible] noncomputable def ec99356_1262_1_563 :
    Nat :=
  Nat.add ec99356_1262_1_505 ec99356_1262_1_553

theorem ec99356_1262_1_564 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) ec99356_1262_1_66 (ec99356_1262_1_431 L) :=
  fun (L : Real) ↦ ec99356_1262_1_520 L ec99356_1262_1_66 (ec99356_1262_1_270 L) (ec99356_1262_1_431 L) (ec99356_1262_1_523 L)

theorem ec99356_1262_1_568 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) ec99356_1262_1_2 ec99356_1262_1_172 :=
  fun (L : Real) ↦ ec99356_1262_1_487 L ec99356_1262_1_2 L ec99356_1262_1_172 (ec99356_1262_1_557 L)

theorem ec99356_1262_1_569 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) ec99356_1262_1_31 ec99356_1262_1_208 :=
  fun (L : Real) ↦ ec99356_1262_1_464 L ec99356_1262_1_31 (ec99356_1262_1_256 L) ec99356_1262_1_208 (ec99356_1262_1_549 L)

theorem ec99356_1262_1_570 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) ec99356_1262_1_10 ec99356_1262_1_176 :=
  fun (L : Real) ↦ ec99356_1262_1_465 L ec99356_1262_1_10 (ec99356_1262_1_256 L) ec99356_1262_1_176 (ec99356_1262_1_548 L)

@[reducible] noncomputable def ec99356_1262_1_571 :
    Nat :=
  Nat.add ec99356_1262_1_526 ec99356_1262_1_552

@[reducible] noncomputable def ec99356_1262_1_573 :
    Nat :=
  Nat.add ec99356_1262_1_510 ec99356_1262_1_560

theorem ec99356_1262_1_575 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) ec99356_1262_1_23 ec99356_1262_1_187 :=
  fun (L : Real) ↦ ec99356_1262_1_493 L ec99356_1262_1_23 (ec99356_1262_1_256 L) ec99356_1262_1_187 (ec99356_1262_1_559 L)

theorem ec99356_1262_1_577 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L)) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_85 (nat_lit 1)) :=
  fun (L : Real) ↦ ec99356_1262_1_452 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048584)) (ec99356_1262_1_569 L)

theorem ec99356_1262_1_580 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L)) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_82 (nat_lit 1)) :=
  fun (L : Real) ↦ ec99356_1262_1_495 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5505028)) (ec99356_1262_1_575 L)

theorem ec99356_1262_1_582 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) ec99356_1262_1_13 ec99356_1262_1_211 :=
  fun (L : Real) ↦ ec99356_1262_1_520 L ec99356_1262_1_13 (ec99356_1262_1_368 L) ec99356_1262_1_211 (ec99356_1262_1_564 L)

theorem ec99356_1262_1_584 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_307 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)

theorem ec99356_1262_1_585 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) d t :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)

theorem ec99356_1262_1_586 :
    ∀ (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_307 d) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)

theorem ec99356_1262_1_587 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_307 (ec99356_1262_1_581 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)

theorem ec99356_1262_1_589 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add k l) Bool.false :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99356_1262_1_588 L)

theorem ec99356_1262_1_590 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_588 L)

theorem ec99356_1262_1_591 :
    ∀ (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_1262_1_588 L)

theorem ec99356_1262_1_592 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add k l) Bool.false :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99356_1262_1_588 L)

theorem ec99356_1262_1_593 :
    ∀ (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_588 L)

theorem ec99356_1262_1_594 :
    ∀ (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add k l) Bool.true :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_588 L)

theorem ec99356_1262_1_595 :
    ∀ (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add k l) (Bool.or s t) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_588 L)

@[reducible] noncomputable def ec99356_1262_1_596 :
    Nat :=
  Nat.add ec99356_1262_1_558 ec99356_1262_1_563

@[reducible] noncomputable def ec99356_1262_1_597 :
    Nat :=
  Nat.add ec99356_1262_1_571 ec99356_1262_1_573

theorem ec99356_1262_1_599 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_295 (ec99356_1262_1_578 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_295 (ec99356_1262_1_270 L) (ec99356_1262_1_578 L) (ec99356_1262_1_587 L)

theorem ec99356_1262_1_600 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_284 (ec99356_1262_1_574 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_284 (ec99356_1262_1_368 L) (ec99356_1262_1_574 L) (ec99356_1262_1_599 L)

theorem ec99356_1262_1_601 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_276 (ec99356_1262_1_562 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_276 (ec99356_1262_1_330 L) (ec99356_1262_1_562 L) (ec99356_1262_1_600 L)

theorem ec99356_1262_1_602 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_265 (ec99356_1262_1_556 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_265 (ec99356_1262_1_356 L) (ec99356_1262_1_556 L) (ec99356_1262_1_601 L)

theorem ec99356_1262_1_603 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)) L (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_307 ec99356_1262_1_248) :=
  fun (L : Real) ↦ ec99356_1262_1_586 L ec99356_1262_1_248 L (ec99356_1262_1_545 L) (ec99356_1262_1_602 L)

theorem ec99356_1262_1_604 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_248 (ec99356_1262_1_545 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_248 L (ec99356_1262_1_545 L) (ec99356_1262_1_602 L)

theorem ec99356_1262_1_605 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_220 (ec99356_1262_1_542 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_220 (ec99356_1262_1_245 L) (ec99356_1262_1_542 L) (ec99356_1262_1_604 L)

theorem ec99356_1262_1_606 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_148 (ec99356_1262_1_535 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_148 ec99356_1262_1_280 (ec99356_1262_1_535 L) (ec99356_1262_1_605 L)

theorem ec99356_1262_1_607 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_98 (ec99356_1262_1_506 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_98 ec99356_1262_1_293 (ec99356_1262_1_506 L) (ec99356_1262_1_606 L)

theorem ec99356_1262_1_608 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_57 (ec99356_1262_1_288 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_57 (ec99356_1262_1_394 L) (ec99356_1262_1_288 L) (ec99356_1262_1_607 L)

theorem ec99356_1262_1_609 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L)) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_307 ec99356_1262_1_11) :=
  fun (L : Real) ↦ ec99356_1262_1_586 L ec99356_1262_1_11 ec99356_1262_1_78 (ec99356_1262_1_136 L) (ec99356_1262_1_608 L)

theorem ec99356_1262_1_610 :
    ∀ (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) ec99356_1262_1_11 (ec99356_1262_1_136 L) :=
  fun (L : Real) ↦ ec99356_1262_1_585 L ec99356_1262_1_11 ec99356_1262_1_78 (ec99356_1262_1_136 L) (ec99356_1262_1_608 L)

theorem ec99356_1262_1_611 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_588 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99356_1262_1_245 L) ec99356_1262_1_302) (Nat.add ec99356_1262_1_379 ec99356_1262_1_371) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99356_1262_1_588 L) (ec99356_1262_1_245 L) ec99356_1262_1_302 ec99356_1262_1_379 ec99356_1262_1_371 (ec99356_1262_1_586 L ec99356_1262_1_220 (ec99356_1262_1_245 L) (ec99356_1262_1_542 L) (ec99356_1262_1_604 L)) (ec99356_1262_1_593 L ec99356_1262_1_293 ec99356_1262_1_364 (nat_lit 1) (ec99356_1262_1_586 L ec99356_1262_1_98 ec99356_1262_1_293 (ec99356_1262_1_506 L) (ec99356_1262_1_606 L)))

theorem ec99356_1262_1_612 :
    ∀ (L : Real), @Eq.{1} Real (ec99356_1262_1_41 L) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_322 ec99356_1262_1_388) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_589 L (ec99356_1262_1_41 L) L ec99356_1262_1_322 ec99356_1262_1_388 (ec99356_1262_1_584 L (nat_lit 1) (ec99356_1262_1_41 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22000)) (ec99356_1262_1_610 L)) (ec99356_1262_1_603 L)

theorem ec99356_1262_1_613 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_322 ec99356_1262_1_388) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_612 L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false L).2

theorem ec99356_1262_1_614 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.mul (Nat.succ (nat_lit 299)) ec99356_1262_1_498) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_591 L ec99356_1262_1_498 Bool.false (nat_lit 299) (ec99356_1262_1_613 L)

theorem ec99356_1262_1_615 :
    ∀ (L : Real), @Eq.{1} Real (ec99356_1262_1_245 L) (ec99356_1262_1_41 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_381 ec99356_1262_1_316) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_589 L (ec99356_1262_1_245 L) (ec99356_1262_1_41 L) ec99356_1262_1_381 ec99356_1262_1_316 (ec99356_1262_1_584 L ec99356_1262_1_220 (ec99356_1262_1_245 L) (ec99356_1262_1_542 L) (ec99356_1262_1_604 L)) (ec99356_1262_1_586 L (nat_lit 1) (ec99356_1262_1_41 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22000)) (ec99356_1262_1_610 L))

theorem ec99356_1262_1_616 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_381 ec99356_1262_1_316) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_615 L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99356_1262_1_192 L) (Real.exp L) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (Real.exp L) ec99356_1262_1_73).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false L).1)))

theorem ec99356_1262_1_617 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.mul (Nat.succ (nat_lit 299)) ec99356_1262_1_491) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_591 L ec99356_1262_1_491 Bool.false (nat_lit 299) (ec99356_1262_1_616 L)

theorem ec99356_1262_1_618 :
    ∀ (L : Real), @Eq.{1} Real ec99356_1262_1_280 ec99356_1262_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_346 ec99356_1262_1_369) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_592 L ec99356_1262_1_124 ec99356_1262_1_280 ec99356_1262_1_346 ec99356_1262_1_369 (ec99356_1262_1_590 L ec99356_1262_1_78 ec99356_1262_1_329 (nat_lit 10) (ec99356_1262_1_584 L ec99356_1262_1_11 ec99356_1262_1_78 (ec99356_1262_1_136 L) (ec99356_1262_1_608 L))) (ec99356_1262_1_586 L ec99356_1262_1_148 ec99356_1262_1_280 (ec99356_1262_1_535 L) (ec99356_1262_1_605 L))

theorem ec99356_1262_1_619 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_346 ec99356_1262_1_369) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_618 L ec99356_1262_1_363

theorem ec99356_1262_1_620 :
    ∀ (L : Real), @LT.lt.{0} Real Real.instLT (ec99356_1262_1_270 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99356_1262_1_245 L) ec99356_1262_1_302) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_417 ec99356_1262_1_508) Bool.true :=
  fun (L : Real) ↦ ec99356_1262_1_594 L (ec99356_1262_1_270 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99356_1262_1_245 L) ec99356_1262_1_302) ec99356_1262_1_417 ec99356_1262_1_508 (ec99356_1262_1_584 L ec99356_1262_1_295 (ec99356_1262_1_270 L) (ec99356_1262_1_578 L) (ec99356_1262_1_587 L)) (ec99356_1262_1_611 L)

theorem ec99356_1262_1_621 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.mul (Nat.succ (nat_lit 299)) ec99356_1262_1_500) Bool.false :=
  fun (L : Real) ↦ ec99356_1262_1_591 L ec99356_1262_1_500 Bool.false (nat_lit 299) (ec99356_1262_1_619 L)

theorem ec99356_1262_1_622 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) ec99356_1262_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_502 ec99356_1262_1_539) (Bool.or Bool.false Bool.true) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_502 ec99356_1262_1_539 Bool.false Bool.true (ec99356_1262_1_617 L)

theorem ec99356_1262_1_626 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) ec99356_1262_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_505 ec99356_1262_1_553) (Bool.or Bool.false Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_505 ec99356_1262_1_553 Bool.false Bool.false (ec99356_1262_1_621 L)

theorem ec99356_1262_1_633 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_527 ec99356_1262_1_516) (Bool.or Bool.false Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_527 ec99356_1262_1_516 Bool.false Bool.false (ec99356_1262_1_591 L ec99356_1262_1_522 Bool.false (nat_lit 99) (ec99356_1262_1_592 L (ec99356_1262_1_330 L) (ec99356_1262_1_356 L) ec99356_1262_1_403 ec99356_1262_1_391 (ec99356_1262_1_584 L ec99356_1262_1_276 (ec99356_1262_1_330 L) (ec99356_1262_1_562 L) (ec99356_1262_1_600 L)) (ec99356_1262_1_586 L ec99356_1262_1_265 (ec99356_1262_1_356 L) (ec99356_1262_1_556 L) (ec99356_1262_1_601 L)) (ec99356_1262_1_345 L))) (ec99356_1262_1_591 L ec99356_1262_1_514 Bool.false (nat_lit 99) (ec99356_1262_1_589 L (ec99356_1262_1_394 L) (ec99356_1262_1_368 L) ec99356_1262_1_347 ec99356_1262_1_407 (ec99356_1262_1_584 L ec99356_1262_1_57 (ec99356_1262_1_394 L) (ec99356_1262_1_288 L) (ec99356_1262_1_607 L)) (ec99356_1262_1_586 L ec99356_1262_1_284 (ec99356_1262_1_368 L) (ec99356_1262_1_574 L) (ec99356_1262_1_599 L)) (ec99356_1262_1_528 L)))

theorem ec99356_1262_1_634 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_534 ec99356_1262_1_503) (Bool.or Bool.false Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_534 ec99356_1262_1_503 Bool.false Bool.false (ec99356_1262_1_591 L ec99356_1262_1_532 Bool.false (nat_lit 99) (ec99356_1262_1_589 L (ec99356_1262_1_368 L) (ec99356_1262_1_278 L) ec99356_1262_1_409 ec99356_1262_1_424 (ec99356_1262_1_584 L ec99356_1262_1_284 (ec99356_1262_1_368 L) (ec99356_1262_1_574 L) (ec99356_1262_1_599 L)) (ec99356_1262_1_593 L (ec99356_1262_1_270 L) ec99356_1262_1_415 (nat_lit 3) (ec99356_1262_1_586 L ec99356_1262_1_295 (ec99356_1262_1_270 L) (ec99356_1262_1_578 L) (ec99356_1262_1_587 L))) (ec99356_1262_1_323 L))) (ec99356_1262_1_614 L)

theorem ec99356_1262_1_644 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_526 ec99356_1262_1_552) (Bool.or Bool.false Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_526 ec99356_1262_1_552 Bool.false Bool.false (ec99356_1262_1_591 L ec99356_1262_1_524 Bool.false (nat_lit 99) (ec99356_1262_1_592 L (ec99356_1262_1_16 L) (ec99356_1262_1_330 L) ec99356_1262_1_393 ec99356_1262_1_405 (ec99356_1262_1_590 L L ec99356_1262_1_390 (nat_lit 6) (ec99356_1262_1_584 L ec99356_1262_1_248 L (ec99356_1262_1_545 L) (ec99356_1262_1_602 L))) (ec99356_1262_1_586 L ec99356_1262_1_276 (ec99356_1262_1_330 L) (ec99356_1262_1_562 L) (ec99356_1262_1_600 L)) (ec99356_1262_1_480 L))) (ec99356_1262_1_634 L)

theorem ec99356_1262_1_645 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) ec99356_1262_1_573 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_571 ec99356_1262_1_573) (Bool.or Bool.false Bool.true) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_571 ec99356_1262_1_573 Bool.false Bool.true (ec99356_1262_1_644 L)

theorem ec99356_1262_1_646 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_505 ec99356_1262_1_553) (Bool.or Bool.false Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_626 L (ec99356_1262_1_633 L)

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

theorem ec56481_1645_1_36 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec56481_1645_1_46 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec56481_1645_1_36 (nat_lit 1)

theorem ec56481_1645_1_134 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec56481_1645_1_131 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_1645_1_131 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec56481_1645_1_131

@[reducible] noncomputable def ec56481_1645_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_1645_1_137

theorem ec56481_1645_1_384 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec56481_1645_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec56481_1645_1_41)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec56481_1645_1_214 ec56481_1645_1_41 Bool.false (nat_lit 10000000000) (nat_lit 0) (ec56481_1645_1_134 ec56481_1645_1_37 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

@[reducible] noncomputable def ec56481_2270_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec56481_2270_1_23

@[reducible] noncomputable def ec56481_2270_1_39 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec56481_2270_1_36

theorem ec56481_2270_1_64 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec56481_2270_1_61 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_2270_1_61 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec56481_2270_1_61

@[reducible] noncomputable def ec56481_2270_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec56481_2270_1_65

theorem ec56481_2270_1_205 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec56481_2270_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec56481_2270_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec56481_2270_1_115 ec56481_2270_1_35 Bool.false (nat_lit 10000000000) (nat_lit 0) (ec56481_2270_1_64 ec56481_2270_1_27 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_IntegerProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ α : Type}

namespace Plan

variable (g : Plan σ α)

/-- Probe supported on the row block of its alternative. -/
def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0

end Plan

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal

/-- Cost of translation of polynomials out of small inputs. -/
theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P

namespace Plan.Point

variable {g : Plan σ α}
  {u k h r : ℝ}
  {z : σ → ℤ}

theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _

end Plan.Point

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

theorem ec96553_2064_1_182 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_2064_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec96553_2064_1_240 ec96553_2064_1_28) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec96553_2064_1_28) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec96553_2064_1_28) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec96553_2064_1_240 ec96553_2064_1_28 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec96553_2064_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec96553_2064_1_54 ec96553_2064_1_255) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@bne.{0} Bool (@instBEqOfDecidableEq.{0} Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 100)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul ec96553_2064_1_54 ec96553_2064_1_255 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 1) (nat_lit 100) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec96553_2064_1_237 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

variable (T : ℕ)

theorem ec96553_3747_1_54 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)

theorem ec96553_3747_1_108 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

theorem ec96553_3747_1_146 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec96553_3747_1_108 (nat_lit 1)

theorem ec96553_3747_1_158 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) y) :=
  ec96553_3747_1_108 (nat_lit 3)

theorem ec96553_3747_1_192 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec96553_3747_1_164 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec96553_3747_1_164 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec96553_3747_1_164

theorem ec96553_3747_1_210 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_221 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_344 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec96553_3747_1_455 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec96553_3747_1_431 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec96553_3747_1_431 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec96553_3747_1_431

theorem ec96553_3747_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec96553_3747_1_436 ec96553_3747_1_135) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec96553_3747_1_135) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec96553_3747_1_135) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec96553_3747_1_436 ec96553_3747_1_135 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec96553_3747_1_1050 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec96553_3747_1_623 Bool.false (nat_lit 10000000000) (nat_lit 1) ec96553_3747_1_548

theorem ec96553_3747_1_2139 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_86 T)) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec96553_3747_1_164 (ec96553_3747_1_86 T) (ec96553_3747_1_2101 T hT) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_4398_1_53 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

theorem ec96553_4398_1_127 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_4398_1_284 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec96553_4398_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec96553_4398_1_390 ec96553_4398_1_42) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec96553_4398_1_42) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec96553_4398_1_42) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec96553_4398_1_390 ec96553_4398_1_42 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec96553_4398_1_645 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_4398_1_518) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec96553_4398_1_518 Bool.false (nat_lit 10000000000) (nat_lit 1) ec96553_4398_1_471

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_PowerSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

variable [NeZero s]

theorem move_base (q : MvPolynomial σ ℤ) (T : ℕ) :
    (aeval (basePow p s) (map (algebraMap ℤ (ZMod p)) q)) ^ T =
      aeval (fun i => (X (i, 0) : WP σ s (ZMod p))) q ^ (T * p ^ (s - 1)) := by
  rw [mul_comm T, pow_mul, ← iterateFrobenius_def, map_aeval, aeval_map_algebraMap,
    aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (WP σ s (ZMod p)) from Subsingleton.elim ..]
  rfl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

theorem ec73979_1394_1_80 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec73979_1394_1_71 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec73979_1394_1_71 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec73979_1394_1_71

theorem ec73979_1394_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec73979_1394_1_148 ec73979_1394_1_59) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec73979_1394_1_59) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec73979_1394_1_59) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73979_1394_1_148 ec73979_1394_1_59 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

variable {ι : Type}

theorem ec73979_3284_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec73979_3284_1_207 ec73979_3284_1_72) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec73979_3284_1_72) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec73979_3284_1_72) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec73979_3284_1_207 ec73979_3284_1_72 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec73979_3284_1_361 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec73979_3284_1_274) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec73979_3284_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec73979_3284_1_274 ec73979_3284_1_86 Bool.false (nat_lit 10000000000) (nat_lit 0) ec73979_3284_1_248

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Upper bound -/

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'

/-! ## Lower bound -/

theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

/-! ## Detection -/

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.ExtendedRiemannHypothesis_Price_FlexTopology
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

instance instT2Space : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space

open Filter

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

variable {T q : ℕ}

theorem ec91635_4426_1_19 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false

theorem ec91635_4426_1_71 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec91635_4426_1_19 Bool.false (nat_lit 0)

theorem ec91635_4426_1_109 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec91635_4426_1_71 (nat_lit 8)

theorem ec91635_4426_1_110 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec91635_4426_1_71 (nat_lit 64)

theorem ec91635_4426_1_159 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec91635_4426_1_258 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91635_4426_1_260 :
    @LE.le.{0} Real Real.instLE ec91635_4426_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec91635_4426_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec91635_4426_1_261 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec91635_4426_1_258.1

theorem ec91635_4426_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec91635_4426_1_348 ec91635_4426_1_81) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec91635_4426_1_81) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec91635_4426_1_81) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec91635_4426_1_348 ec91635_4426_1_81 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec91635_4426_1_740 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_4426_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91635_4426_1_487 Bool.false (nat_lit 10000000000) (nat_lit 1) ec91635_4426_1_438

theorem ec91635_4426_1_772 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec91635_4426_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec91635_4426_1_97)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91635_4426_1_487 ec91635_4426_1_97 Bool.false (nat_lit 10000000000) (nat_lit 0) ec91635_4426_1_438

section

theorem ec91635_5525_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec91635_5525_1_89 ec91635_5525_1_30) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec91635_5525_1_30) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec91635_5525_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec91635_5525_1_89 ec91635_5525_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

end

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (T : ℕ)

theorem ec24948_3334_1_34 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_87

theorem ec24948_3334_1_131 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec24948_3334_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec24948_3334_1_89

@[reducible] noncomputable def ec24948_3334_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) ec24948_3334_1_92

@[reducible] noncomputable def ec24948_3334_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_3334_1_80

@[reducible] noncomputable def ec24948_3334_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec24948_3334_1_86

@[reducible] noncomputable def ec24948_3334_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_87

@[reducible] noncomputable def ec24948_3334_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_3334_1_87

@[reducible] noncomputable def ec24948_3334_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_95

@[reducible] noncomputable def ec24948_3334_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_3334_1_87

theorem ec24948_3334_1_209 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_3334_1_509 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec24948_3334_1_491 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_3334_1_491 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec24948_3334_1_491

@[reducible] noncomputable def ec24948_3334_1_536 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_3334_1_527

@[reducible] noncomputable def ec24948_3334_1_537 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_3334_1_527

@[reducible] noncomputable def ec24948_3334_1_538 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_527

theorem ec24948_3334_1_595 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_3334_1_491 ec24948_3334_1_105) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec24948_3334_1_105) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec24948_3334_1_105) :=
  ec24948_3334_1_509 ec24948_3334_1_105 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec24948_3334_1_596 :
    Real :=
  ec24948_3334_1_474 ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_611 :
    Real :=
  ec24948_3334_1_531 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_648 :
    Real :=
  ec24948_3334_1_531 ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_652 :
    Real :=
  ec24948_3334_1_557 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_653 :
    Real :=
  ec24948_3334_1_530 ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_706 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_3334_1_688

theorem ec24948_3334_1_735 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) ec24948_3334_1_646 (nat_lit 1) (nat_lit 2) → @Eq.{1} Real ec24948_3334_1_646 (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) :=
  @ec24948_3334_1_254 ec24948_3334_1_646

theorem ec24948_3334_1_739 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) ec24948_3334_1_649 (nat_lit 1) (nat_lit 2) → @Eq.{1} Real ec24948_3334_1_649 (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) :=
  @ec24948_3334_1_254 ec24948_3334_1_649

theorem ec24948_3334_1_906 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec24948_3334_1_37 (ec24948_3334_1_865 T)

theorem ec24948_3334_1_1043 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec24948_3334_1_668) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec24948_3334_1_138)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_3334_1_668 ec24948_3334_1_138 Bool.false (nat_lit 10000000000) (nat_lit 0) ec24948_3334_1_595

theorem ec24948_3334_1_1158 :
    ∀ (T : Nat) {b b' c : Real}, @Eq.{1} Real (ec24948_3334_1_288 T) (ec24948_3334_1_1084 T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1084 T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_288 T) b) c :=
  fun (T : Nat) ↦ @ec24948_3334_1_38 (ec24948_3334_1_288 T) (ec24948_3334_1_1084 T)

theorem ec24948_3334_1_1356 :
    @Eq.{1} Real (ec24948_3334_1_556 ec24948_3334_1_374) (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_3334_1_556 ec24948_3334_1_374) (nat_lit 2) ec24948_3334_1_282 (@ec24948_3334_1_609 ec24948_3334_1_374 (nat_lit 1) (nat_lit 2) (nat_lit 2) ec24948_3334_1_480 ec24948_3334_1_372 ec24948_3334_1_364 ec24948_3334_1_56)

theorem ec24948_3334_1_1358 :
    @Eq.{1} Real (ec24948_3334_1_382 ec24948_3334_1_370 ec24948_3334_1_369) (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_3334_1_382 ec24948_3334_1_370 ec24948_3334_1_369) (nat_lit 1) ec24948_3334_1_282 (@ec24948_3334_1_489 ec24948_3334_1_370 ec24948_3334_1_369 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec24948_3334_1_480 ec24948_3334_1_363 ec24948_3334_1_372 ec24948_3334_1_78)

theorem ec24948_3334_1_1706 :
    @Eq.{1} Real ec24948_3334_1_649 (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) :=
  ec24948_3334_1_739 ec24948_3334_1_1688

theorem ec24948_3334_1_1734 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_369 ec24948_3334_1_223) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_1196 ec24948_3334_1_1712 ec24948_3334_1_135 ec24948_3334_1_56

theorem ec24948_3334_1_1748 :
    @Eq.{1} Real ec24948_3334_1_649 (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) :=
  ec24948_3334_1_739 ec24948_3334_1_1735

theorem ec24948_3334_1_1789 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_3334_1_288 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_3334_1_913 T (ec24948_3334_1_288 T) ec24948_3334_1_366 ec24948_3334_1_419 (ec24948_3334_1_1770 T)

theorem ec24948_4418_1_87 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec24948_4418_1_122 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec24948_4418_1_87 (nat_lit 1)

theorem ec24948_4418_1_463 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec24948_4418_1_438 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_4418_1_438 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec24948_4418_1_438

theorem ec24948_4418_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_4418_1_438 ec24948_4418_1_80) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec24948_4418_1_80) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec24948_4418_1_80) :=
  ec24948_4418_1_463 ec24948_4418_1_80 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec24948_4418_1_801 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_60 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_171 (ec24948_4418_1_60 T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_4418_1_171 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec24948_4418_1_171 ec24948_4418_1_121 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24948_4418_1_103))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec24948_4418_1_103 T hT).1

theorem ec24948_4418_1_837 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules T).2 (ec24948_4418_1_801 T hT)

theorem ec24948_4418_1_956 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec24948_4418_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec24948_4418_1_121)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_4418_1_610 ec24948_4418_1_121 Bool.false (nat_lit 10000000000) (nat_lit 0) ec24948_4418_1_540

@[reducible] noncomputable def ec24948_5067_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec24948_5067_1_58

@[reducible] noncomputable def ec24948_5067_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5067_1_56

@[reducible] noncomputable def ec24948_5067_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec24948_5067_1_50

@[reducible] noncomputable def ec24948_5067_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec24948_5067_1_51

@[reducible] noncomputable def ec24948_5067_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec24948_5067_1_62

@[reducible] noncomputable def ec24948_5067_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_5067_1_56

theorem ec24948_5067_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_5067_1_328 ec24948_5067_1_78) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec24948_5067_1_78) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec24948_5067_1_78) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec24948_5067_1_328 ec24948_5067_1_78 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec24948_5067_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec24948_5067_1_428

theorem ec24948_5067_1_531 :
    @LE.le.{0} Real Real.instLE ec24948_5067_1_88 ec24948_5067_1_345 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_5067_1_345 ec24948_5067_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_5067_1_345 ec24948_5067_1_88 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec24948_5067_1_641 :
    @LE.le.{0} Real Real.instLE ec24948_5067_1_88 ec24948_5067_1_56 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec24948_5067_1_88 ec24948_5067_1_345 ec24948_5067_1_56 ec24948_5067_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_5067_1_56 ec24948_5067_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

theorem ec24948_5651_1_107 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

theorem ec24948_5651_1_141 :
    ∀ (T : Nat) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_89 T)

theorem ec24948_5651_1_159 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec24948_5651_1_131 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_131 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5651_1_131

theorem ec24948_5651_1_167 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5651_1_170 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5651_1_243 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec24948_5651_1_341 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec24948_5651_1_339 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_339 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5651_1_339

theorem ec24948_5651_1_427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_5651_1_326 ec24948_5651_1_114) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec24948_5651_1_114) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec24948_5651_1_114) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec24948_5651_1_326 ec24948_5651_1_114 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec24948_5651_1_574 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_89 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_164 (ec24948_5651_1_89 T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_5651_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec24948_5651_1_164 ec24948_5651_1_131 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24948_5651_1_96))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec24948_5651_1_96 T hT).1

theorem ec24948_5651_1_650 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24948_5651_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec24948_5651_1_460 Bool.false (nat_lit 10000000000) (nat_lit 1) ec24948_5651_1_427

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorTranslation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation with precision gain

Translation by multiples of ℓ mixes high Taylor coefficients down into low
ones, but with corresponding powers of ℓ. Thus knowing coefficients through `J` is
enough to translate **modulo ℓ^b**, restricting output order to `D ≤ J-b`.
This truncated translation is represented by an integer matrix, and its entries may be
taken small (modulo ℓ^b).
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {D J b : ℕ} {ℓ : ℤ}

lemma drop_coeff {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) (k n : σ →₀ ℕ) (c : ℤ)
    (hk : k.degree + b ≤ n.degree) :
    ℓ ^ b ∣ coeff k (translate a (monomial n c)) := by
  have hn : b ≤ (n - k).degree := by
    have := Finsupp.degree_mono (le_tsub_add : n ≤ n - k + k)
    rw [map_add] at this
    omega
  rw [coeff_translate_monomial]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow ℓ hn).trans ?_) _
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (ha i) _

variable [Finite σ]

/-- Truncated translation taking coefficient rows through order `J`
to coefficient rows through order `D`, modulo `ℓ ^ b`. -/
theorem shift_matrix (h : D + b ≤ J) (hℓ : 0 < ℓ)
    {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) :
    ∃ M : Matrix (Mon σ J) (Mon σ D) ℤ, (∀ j k, |M j k| ≤ ℓ ^ b) ∧
      ∀ (p : MvPolynomial σ ℤ) k,
        ∑ j, coeff j.val p * M j k ≡ coeff k.val (translate a p) [ZMOD ℓ ^ b] := by
  let M : Matrix (Mon σ J) (Mon σ D) ℤ :=
    .of fun j k ↦ coeff k.val (translate a (monomial j.val 1)) % (ℓ ^ b)
  refine ⟨M, ?_, ?_⟩
  · intro j k
    have hpos : 0 < ℓ ^ b := Int.pow_pos hℓ
    simp only [M, Matrix.of_apply]
    rw [abs_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact (Int.emod_lt_of_pos _ hpos).le
  intro p k
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coeff_add_apply, add_mul, Finset.sum_add_distrib, map_add]
    exact hp.add hq
  | monomial n c =>
    classical
    by_cases hn : n.degree ≤ J
    · let j : Mon σ J := ⟨n, hn⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · have e : coeff k.val (translate a (monomial n c)) =
            c * coeff k.val (translate a (monomial n 1)) := by
          rw [coeff_translate_monomial, coeff_translate_monomial, mul_one, ← mul_assoc,
            mul_comm c]
        rw [coeff_monomial_apply, ite_eq_left rfl, e]
        exact (Int.mod_modEq _ _).mul_left _
      · intro x _ hx
        have hne : n ≠ x.val := Ne.symm (fun he ↦ hx (Mon.ext he))
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]
    · rw [Finset.sum_eq_zero]
      · exact (Int.modEq_zero_iff_dvd.mpr (drop_coeff ha _ _ _
          (((Nat.add_le_add_right k.le b).trans h).trans (le_of_not_ge hn)))).symm
      · intro x _
        have hne : n ≠ x.val := fun he ↦ hn (he ▸ x.le)
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable (T : ℕ)

theorem ec98438_982_1_146 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec98438_982_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec98438_982_1_29)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec98438_982_1_101 ec98438_982_1_29 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec98438_982_1_64 ec98438_982_1_25 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

theorem ec98438_1632_1_36 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec98438_1632_1_269 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_1632_1_25 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_1632_1_57 (ec98438_1632_1_25 T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec98438_1632_1_57 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec98438_1632_1_57 ec98438_1632_1_46 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec98438_1632_1_32))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec98438_1632_1_32 T hT).1

theorem ec98438_1632_1_298 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec98438_1632_1_186) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec98438_1632_1_46)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec98438_1632_1_186 ec98438_1632_1_46 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec98438_1632_1_107 ec98438_1632_1_44 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

theorem ec4053_686_1_80 :
    ∀ (T : Nat) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec4053_686_1_36 T)

theorem ec4053_686_1_112 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec4053_686_1_222 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec4053_686_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec4053_686_1_286 ec4053_686_1_40) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec4053_686_1_40) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec4053_686_1_40) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4053_686_1_286 ec4053_686_1_40 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec4053_686_1_508 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4053_686_1_369) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4053_686_1_369 Bool.false (nat_lit 10000000000) (nat_lit 1) ec4053_686_1_340

theorem ec4053_1551_1_206 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec4053_1551_1_361 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec4053_1551_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec4053_1551_1_441 ec4053_1551_1_79) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec4053_1551_1_79) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec4053_1551_1_79) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4053_1551_1_441 ec4053_1551_1_79 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec4053_1551_1_732 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4053_1551_1_552) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec4053_1551_1_552 Bool.false (nat_lit 10000000000) (nat_lit 1) ec4053_1551_1_510

theorem ec4053_1551_1_748 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec4053_1551_1_552) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec4053_1551_1_100)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4053_1551_1_552 ec4053_1551_1_100 Bool.false (nat_lit 10000000000) (nat_lit 0) ec4053_1551_1_510

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_PolynomialRelations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_neg _root_.OAI.NumberTheory.Transcendence.Arith.height_one _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recognizing polynomial relations

In a model we'll need nonvanishing of every *internal* polynomial of standard-bounded
degree with small coefficients at a point `x` externally algebraically independent over
the small field. We use the following simple predicate: a pair of values obtained by
bounded-depth expressions evaluated at `x` and `y`. Its key property is the recursion;
in the transfer this will let us realize the pair as evaluations of an external polynomial.

In the ordinary world we show that requiring the second output to equal zero whenever
the first is zero ensures nonvanishing in the relevant range. The second evaluation is
convenient as a witness that a polynomial is really nonzero; no need to identify any
particular coefficient.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

variable {d n D : ℕ} {x y : ℕ → ℚ} {L : ℝ}

theorem pair_sum {ι : Type} (s : Finset ι) (a b : ι → ℚ)
    (h : ∀ i ∈ s, Pair d x y L n (a i) (b i)) (hL : 0 ≤ L) :
    Pair d x y L (n + s.card) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply Pair.mono _ (Nat.zero_le _)
    rw [Pair, ← Int.cast_zero (R := ℚ), height_intCast]
    simpa using hL
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, Finset.card_insert_of_notMem hs, ← add_assoc,
      Pair]
    exact .inr (.inl ⟨_, _, _, _,
      (h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right ..),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), rfl, rfl⟩)

variable {p : MvPolynomial (Fin d) ℤ}

theorem pair_ev (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    Pair d x y L (D + (D + 1) ^ d) (ev x p) (ev y p) := by
  have hc' (m) : height ((p.coeff m : ℤ) : ℚ) ≤ L := by
    rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
    exact max_le (one_le_exp hL) (hc _)
  have hs : p.support.card ≤ (D + 1) ^ d := by
    apply p.card_support_le.trans
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _
  apply Pair.mono _ (Nat.add_le_add_left hs D)
  conv => arg 6; rw [p.as_sum, map_sum]
  conv => arg 7; rw [p.as_sum, map_sum]
  exact pair_sum _ _ _ (fun m hm =>
    (pair_monomial m _ (hc' m)).mono ((degree_le_totalDegree hm).trans hd)) hL

theorem eval_ne_zero_of_pair
    (avoid : ∀ y b, Pair d x y L (D + (D + 1) ^ d) 0 b → b = 0)
    (z : Fin d → ℤ) (hz : ∀ i, (z i : ℚ) = x i)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ D) (hL : 0 ≤ L)
    (hc : ∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp L) :
    eval z p ≠ 0 := by
  intro he
  have hx : ev x p = 0 := by rw [← cast_eval z hz, he, Int.cast_zero]
  apply hp
  apply MvPolynomial.funext
  intro w
  let y : ℕ → ℚ := fun i => if h : i < d then w ⟨i, h⟩ else 0
  have hwy : ∀ i, (w i : ℚ) = y i := by intro i; simp [y, i.isLt]
  apply Int.cast_injective (α := ℚ)
  rw [map_zero, Int.cast_zero, cast_eval w hwy]
  exact avoid y _ (hx ▸ pair_ev hd hL hc)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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
-- module Solutions.OAIQ844VE.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Powers

lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]

end Powers

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

end Budget

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-! ## Arithmetic -/


lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]

lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]


lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]

/-! ## Realizing orders -/

lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]

lemma logv_prime (v w : FinPlace ℚ) [Decidable (w = v)] :
    logv (.fin v) w.resPrime.val = if w = v then -step v else 0 := by
  rw [logv, Place.abv_fin]
  split_ifs with h
  · subst w
    rw [v.abv_resPrime, Real.log_inv, step]
  · have hw : (w.resPrime.val : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [v.prime_mem_iff _ w.resPrime.property]
      exact fun he => h (FinPlace.rat_resPrime_injective (Subtype.ext he.symm))
    have : v.abv w.resPrime.val = 1 := by
      simpa using (v.abv_eq_one_iff _).mpr hw
    rw [this, Real.log_one]


/-! ## Costs -/

/-! ## Scaling and bounds -/

open Asymptotics


/-! ## Logarithmic Jacobians -/

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Fields_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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

variable [CharZero E]

section

variable (F s K L)

theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]

end


/-! ## Change of base -/

section
omit [CharZero E]

variable (K)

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

theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩

end

theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]


/-! ## Derivations -/

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant in a many-sorted model: row operations

Transfer some laws for the determinant, which will suffice to identify it externally.
A vector is an internal function on internal naturals; the determinant is a function
of the size and an array of such vectors.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def detLaws : Event (fun M : ManySortedModel C => DetLaws M) := by
  exact (ec3963_1608_1_265 C (ec3963_1608_1_268 C))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_DominatingDensity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.Transfer.Loeb.Density.instIsFiniteMeasureSpotμ _root_.OAI.NumberTheory.EffectiveVojta.Transfer.Loeb.Density.instMeasurableSpaceSpot _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Abstract cost system; a density controlling countably many costs

We isolate what is needed for Loeb measure and integration:
a module of internal finitely supported functions (costs),
an internal positive linear functional (mean),
ability to clip on internal sets, and countable saturation on
costs and places.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable (L : Costs R A P)

namespace Costs

/-- A common density controlling countably many costs of limited L¹ norm.
We can even arrange that costs among these of infinitesimal norm have
infinitesimal scaled value at **every** spot. -/
theorem exists_density {ι : Type*} [Countable ι] [Nonempty ι] (x : ι → A)
    (hx : ∀ i, Limited (L.mean |x i|)) {δ : R} (hδ : 0 < δ) (ht : Tiny δ) :
    ∃ D : Density L, ∀ i, Controlled D.d (x i) ∧
      (Tiny (L.mean |x i|) → ∀ v, 0 < L.eval v D.d → Tiny (L.eval v (x i) / L.eval v D.d)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  let m (i : ℕ) := (L.mean |x (f i)| + δ) * 2 ^ i
  have hm (i : ℕ) : 0 < m i :=
    mul_pos (add_pos_of_nonneg_of_pos (L.mean_nonneg (abs_nonneg _)) hδ) (by positivity)
  let a (i : ℕ) := (m i)⁻¹ • |x (f i)|
  have ha (i) : 0 ≤ a i := by
    refine L.le.mpr fun v => ?_
    rw [map_zero, map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hm i).le) (L.eval_nonneg (abs_nonneg _) _)
  have hb (i) : L.mean (a i) ≤ 2⁻¹ ^ i := by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)]
    dsimp only [m]
    rw [mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    exact le_add_of_nonneg_right hδ.le
  obtain ⟨d, hd⟩ := L.satCost a 2 fun n => by
    refine ⟨∑ i ∈ Finset.range n, a i, fun i hi => ⟨?_, ?_⟩⟩
    · exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr hi)
    · rw [map_sum]
      refine (Finset.sum_le_sum (fun j _ => hb j)).trans ?_
      rw [Finset.range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num)).trans (by norm_num)
  have hd₀ : 0 ≤ d := (ha 0).trans (hd 0).1
  refine ⟨⟨d, hd₀, (Limited.ofNat 2).of_le (L.mean_nonneg hd₀) (hd 0).2⟩, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := hf j
  dsimp only
  have he (v : P) : |L.eval v (x (f i))| ≤ m i * L.eval v d := by
    refine (L.abs_le_iff.mp le_rfl v).trans ?_
    have hv := L.eval_mono v (hd i).1
    rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)] at hv
  have h2 : Limited ((2 : R) ^ i) := (Limited.ofNat 2).pow i
  constructor
  · have : Limited (m i) := ((hx _).add ht.limited).mul h2
    obtain ⟨n, hn⟩ := this
    refine ⟨n, L.abs_le_iff.mpr fun v => (he v).trans ?_⟩
    rw [map_nsmul, nsmul_eq_mul]
    gcongr
    · exact L.eval_nonneg hd₀ _
    · exact (le_abs_self _).trans hn
  · intro hl v hv
    have : Tiny (m i) := (hl.add ht).mul_limited h2
    apply this.of_abs_le
    rw [abs_div, abs_of_pos hv, abs_of_pos (hm i), div_le_iff₀ hv]
    exact he v

end Costs

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the jet estimate

Here we simply transfer the estimate itself to a model. The body is formally
first order; the main work (to come) is in showing this raw transfer gives the right
results about *external* notions of finite tuples, smallness, independence etc.
We also transfer some elementary rules for jets and for `Pair`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

open ManySortedModel

variable {M : ManySortedModel C}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def tower (k : M.N) : M.ty (.real ⟶ₛ .real) :=
  M.fn (.nat ⟶ₛ .real ⟶ₛ .real) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 413034406400399758840999289) (instOfNatNat (nat_lit 413034406400399758840999289))))) (fun _ k => Real.exp^[k]) k

/-- The fixed tower height from `Jacobian.IntegerJacobianBound`. -/
def T (M : ManySortedModel C) : M.ty (.real ⟶ₛ .real) := tower (10 ^ 2)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes

For any finite list of tests, mark all finite places where their
(nonzero) values might fail to be units. Marking is done by an
ordinary squarefree integer of bounded height, hence at marked
places it has valuation exactly one in rational steps.

This lemma is used to plant a variable-uniformizer function
in a limit field, so we can read the cost in the localized
determinant estimate at limit places.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  left
  refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
  intro i hi
  have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
  simp only [map_mul, abv_one v hv, one_mul] at h'
  refine le_antisymm (h' (.inl i)) ?_
  have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
  rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LimitFields
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.Transfer.Packet.instCountableE _root_.OAI.NumberTheory.EffectiveVojta.Transfer.Packet.instCountableL _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing a field for the arithmetic limit

Realize the invariant field in the internal rationals and construct
the subfield of small height used in the logarithmic Jacobian bound.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer

namespace Packet

end Packet

open IntermediateField OAI.NumberTheory.Transcendence.Fields

variable {U : Type} [Field U] [CharZero U]

/-- Given a finitely generated field F and a possibly large field k of constants,
extract a finitely generated k₀ capturing all algebraic dependence over k
among tuples in the compositum F k₀. -/
lemma capture (F k : IntermediateField ℚ U) (hF : F.FG) :
    ∃ k₀ : IntermediateField ℚ U, k₀.FG ∧ k₀ ≤ k ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ k₀ ⊔ F) →
        AlgebraicIndependent k₀ x → AlgebraicIndependent k x := by
  let d (K : IntermediateField ℚ U) := dSpan ℚ (K : Set U)
  have hdF : (d F).FG := by
    obtain ⟨s, hs⟩ := hF
    rw [← hs]
    unfold d
    rw [dSpan_adjoin]
    exact Submodule.fg_span (s.finite_toSet.image _)
  -- Enclose dF ∩ dk in dk₀.
  obtain ⟨s, hs⟩ : (d F ⊓ d k).FG := hdF.of_le inf_le_left
  have h : Submodule.span U (s : Set _) ≤ d k := hs.symm ▸ inf_le_right
  obtain ⟨t, ht, hst⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.mp h)
  obtain ⟨a, ha, hf, he⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  let k₀ := adjoin ℚ a
  have hk : k₀ ≤ k := adjoin_le_iff.mpr ha
  have h₀ : d F ⊓ d k ≤ d k₀ := by
    rw [← hs]
    unfold d k₀
    rw [dSpan_adjoin, dSpan, he]
    exact Submodule.span_le.mpr hst
  -- The intersection can now be computed exactly.
  have h₁ : d (k₀ ⊔ F) ⊓ d k = d k₀ := by
    rw [show d (k₀ ⊔ F) = d k₀ ⊔ d F from dSpan_sup ..,
      sup_inf_assoc_of_le _ (dSpan_mono hk), sup_eq_left.mpr h₀]
  refine ⟨k₀, fg_adjoin_of_finite hf, hk, fun {I} x hm hx => ?_⟩
  rw [ai_field_iff] at hx ⊢
  have hx' : dSpan ℚ (Set.range x) ≤ d (k₀ ⊔ F) :=
    dSpan_mono (Set.range_subset_iff.mpr hm)
  exact ⟨hx.1, fun _ l r => hx.2 l ((le_inf (l.trans hx') r).trans h₁.le)⟩

variable {R : Type} [Field R] [CharZero R]

variable {G K : Type} [Group G] [MulSemiringAction G U]

lemma augment (B : Subfield U) (F : Subfield U) [IsInvariantSubfield G F]
    [Algebra.EssFiniteType ℚ F] (hF : F ≤ B)
    (k : IntermediateField ℚ U) (hb : k ≤ overQ B)
    (hk : ∀ x ∈ k, ∀ g : G, g • x = x) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      F ≤ E ∧ E ≤ B ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ E) →
        AlgebraicIndependent (↥(k ⊓ overQ E)) x → AlgebraicIndependent k x := by
  have fg : (overQ F).FG := essFiniteType_iff.mp (inferInstanceAs (Algebra.EssFiniteType ℚ F))
  obtain ⟨k₀, fg₀, hk₀, h⟩ := capture _ k fg
  let e := k₀ ⊔ overQ F
  have left : k₀ ≤ e := le_sup_left
  have right : overQ F ≤ e := le_sup_right
  refine ⟨e.toSubfield, essFiniteType_iff.mpr (fg_sup fg₀ fg), ⟨?_⟩, right,
    show e ≤ overQ B from sup_le (hk₀.trans hb) hF, fun x hx hx' =>
      h x hx (hx'.mono_base (le_inf hk₀ left))⟩
  intro g x hx
  suffices e ≤ e.comap (MulSemiringAction.toRingHom G U g).toRatAlgHom from this hx
  refine sup_le (fun y hy => ?_) (fun _ hy => right (IsInvariantSubfield.smul_mem g hy))
  change g • y ∈ e
  rw [hk y (hk₀ hy)]
  exact left hy

variable [Finite G] [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- Package up conjugate subfields in the ambient G-field U,
with invariant field R. Here B is a bounding field,
k a field of constants, and u a marked element.

Find a finitely generated G-stable E inside both U and B,
containing u and the conjugate fields, and such that on its
invariant field L the algebraic dependence over k can already
be seen over k ∩ L.
-/
lemma exists_packet
    (r : R →+* U) (hr : ∀ x, (∀ g : G, g • x = x) ↔ x ∈ Set.range r)
    (θ : G → K →+* U) (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (B : Subfield U) (hb : ∀ g x, θ g x ∈ B)
    (k : Subfield R) (hk : ∀ x ∈ k, r x ∈ B)
    (u : R) (hu : r u ∈ B) :
    ∃ (W : Packet G K) (φ : W.E →+* U) (ψ : W.L →+* R),
      (∀ x, φ x ∈ B) ∧
      (∀ (g : G) x, φ (g • x) = g • φ x) ∧
      (∀ g x, φ (W.θ g x) = θ g x) ∧
      (∀ x, r (ψ x) = φ (algebraMap W.L W.E x)) ∧
      u ∈ Set.range ψ ∧
      ∀ {I : Type} (x : I → W.L), AlgebraicIndependent (k.comap ψ) x →
        AlgebraicIndependent k (ψ ∘ x) := by
  -- Find E by the stable-field lemma followed by the augmentation.
  obtain ⟨F, _, _, hθF, huF, hFB⟩ :=
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.stable θ hθ (r u) ((hr _).mpr ⟨_, rfl⟩) B hb hu
  let kU := (overQ k).map r.toRatAlgHom
  have hkU : kU ≤ overQ B := map_le_iff_le_comap.mpr hk
  have hfix : ∀ x ∈ kU, ∀ g : G, g • x = x := by
    rintro _ ⟨y, _, rfl⟩
    exact (hr _).mpr ⟨y, rfl⟩
  obtain ⟨E, _, _, hFE, hEB, hai⟩ := augment B F hFB kU hkU hfix

  -- Realize L inside R.
  let L := FixedPoints.subfield G (↥E)
  let f := E.subtype.comp L.subtype
  obtain ⟨ψ, hψ⟩ := factor r f fun x =>
    (hr _).mp (fun g => congrArg Subtype.val (x.property g))
  have lift {z : R} (hz : r z ∈ E) : z ∈ Set.range ψ := by
    let y : L := ⟨⟨_, hz⟩, fun g => Subtype.ext ((hr _).mpr ⟨_, rfl⟩ g)⟩
    exact ⟨y, r.injective (hψ y)⟩
  let W : Packet G K := {
    E := E
    θ g := (θ g).codRestrict E (fun x => hFE (hθF g x))
    smul_θ g h x := Subtype.ext (hθ g h x)
    L := L
    fixed x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  }
  refine ⟨W, E.subtype, ψ, fun x => hEB x.property, fun _ _ => rfl, fun _ _ => rfl,
    hψ, lift (hFE huF), ?_⟩

  -- Algebraic independence.
  intro I x hx
  let ι := (r.comp ψ).toRatAlgHom
  change AlgebraicIndependent (overQ (k.comap ψ)) x at hx
  change AlgebraicIndependent (overQ k) _
  apply (ai_map_iff r.toRatAlgHom).mp
  have mem (y : L) : ι y ∈ E := by
    show r (ψ y) ∈ E
    rw [hψ]
    exact y.val.property
  refine hai (ι ∘ x) (fun i => mem (x i)) (((ai_map_iff ι).mpr hx).mono_base ?_)
  rintro _ ⟨⟨z, hz, rfl⟩, hE⟩
  obtain ⟨y, rfl⟩ := lift hE
  exact ⟨y, hz, rfl⟩

end OAI.NumberTheory.EffectiveVojta.Transfer
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LimitingGloballyValuedField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


/-!
# Constructing a limiting globally valued field

Variant of `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction` using the `Costs`
and Loeb-measure construction. From a suitable cost-valued log on
a countable field we get a density and globally valued field on its spots. All
elements with infinitesimal L¹ log norm are trivial everywhere.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

open _root_.MeasureTheory

variable {E : Type} [Field E]

variable {R A : Type*} {P : Type}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]

theorem Costs.exists_globallyValuedField (L : Costs R A P) [Countable E]
    {δ : R} (hδ : 0 < δ) (ht : Tiny δ)
    (c : E → A) (h0 : c 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → c (x * y) = c x + c y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ∀ p, L.eval p (c (x + y)) ≤
      (L.eval p (c x) ⊔ L.eval p (c y)) + (L.eval p (c 2) ⊔ 0))
    (prod : ∀ x, L.mean (c x) = 0)
    (bound : ∀ x, Limited (L.mean |c x|))
    (two : Tiny (L.mean |c 2|)) :
    ∃ (D : Density L) (G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot), G.μ = D.μ ∧
      (∀ x, Controlled D.d (c x)) ∧
      (∀ v x, Real.log (G.abs v x) = D.read (c x) v) ∧
      (∀ x, Tiny (L.mean |c x|) → ∀ v, G.abs v x ≤ 1) := by
  obtain ⟨D, hD⟩ := L.exists_density c bound hδ ht
  have small (x : E) (hx : Tiny (L.mean |c x|)) (v : D.Spot) : D.read (c x) v = 0 :=
    ((hD x).2 hx v.place v.pos).st_eq_zero
  have local_abs (v : D.Spot) :
      ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = D.read (c x) v := by
    let l x := D.ratio (c x) v
    have hl (x) : Limited (l x) := D.limited_ratio (hD x).1 v
    have l0 : l 0 = 0 := by simp [l, Density.ratio, h0]
    have l2 : st (l 2) = 0 := small 2 two v
    refine make_abs (fun x => st (l x)) (by simp [l0]) ?_ ?_
    · intro x y hx hy
      rw [← (hl x).st_add (hl y)]
      simp [l, Density.ratio, hm hx hy, add_div]
    · intro x y hx hy h
      have hle : l (x + y) ≤ (l x ⊔ l y) + (l 2 ⊔ l 0) := by
        dsimp only [l, Density.ratio]
        rw [max_div_div_right v.pos.le, max_div_div_right v.pos.le, ← add_div, h0, map_zero]
        exact div_le_div_of_nonneg_right (ha hx hy h v.place) v.pos.le
      have hb := (hl x).max (hl y)
      have hc := (hl 2).max (hl 0)
      have hh := (hl _).st_le (hb.add hc) hle
      rwa [hb.st_add hc, (hl x).st_max (hl y), (hl 2).st_max (hl 0),
        l0, st_zero, l2, sup_idem, add_zero] at hh
  choose a hna he using local_abs
  let G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot :=
    { μ := D.μ
      abs := a
      nonarch := hna
      integrable x := by simp_rw [he]; exact D.integrable (hD x).1
      prod_eq x := by simp_rw [he]; rw [D.integral (hD x).1, prod x, st_zero]
      small := .inl inferInstance }
  refine ⟨D, G, rfl, fun x => (hD x).1, he, fun x hx v => le_of_not_gt fun h => ?_⟩
  exact (Real.log_pos h).ne' ((he v x).trans (small x hx v))

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LogDerivatives
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- jac_expand, exists_indep_in

 -- det_diffMatrix_ne

/-!
# Algebraic lemmas on logarithmic derivatives

We use dlog Jacobians built from derivations over the small field (rather than over
ℚ as in the previous theorem). This file adapts a few lemmas and handles the base
change needed to transport the dlog determinant. We also prove
two algebraic lemmas towards making independent auxiliary perturbations: selecting with
derivations killing the given data, and proving independence by varying a rescaled log
of an absolute value.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {k F I : Type} [Field k] [Field F] [Algebra k F]

section
variable [Fintype I] [DecidableEq I]

variable [CharZero F] [CharZero k] {D : I → Derivation k F F} {y : I → F}

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent k y := by
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  let A := Matrix.of fun i j => D i (y j)
  have he : L ∘ ((KaehlerDifferential.D k F) ∘ y) = A.col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diff_ne h)

end

open IntermediateField

section Transport
variable {E : Type} [Field E] [Algebra k E]
-- Here F need not have k-algebra structure
omit [Algebra k F]

lemma det_ne [Fintype I] [DecidableEq I] [CharZero k]
    (b : Module.Basis I E Ω[E⁄k]) {x : I → E} (hx : AlgebraicIndependent k x) :
    b.det (fun i => dlog k (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have h : LinearIndependent E (fun i => dlog k (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

variable (φ : E →+* F) (K : Subfield F)
  (hk : ∀ a : k, φ (algebraMap k E a) ∈ K)
  {x : I → E} (hg : adjoin k (Set.range x) = ⊤)
include hk hg

lemma lift [CharZero F] (hi : AlgebraicIndependent K (φ ∘ x))
    (d : Derivation k E E) :
    ∃ D : Derivation K F F, ∀ z : E, D (φ z) = φ (d z) := by
  obtain ⟨D, hD⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => φ (d (x i)))
  refine ⟨D, fun z => ?_⟩
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hD i
  | algebraMap a =>
    rw [d.map_algebraMap, map_zero]
    exact D.map_algebraMap ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2]
  | inv _ _ h => simp only [map_inv₀, Derivation.leibniz_inv, smul_eq_mul, map_mul, map_neg,
      map_pow, h]
  | mul _ _ _ _ h1 h2 => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h1, h2]

lemma det_directions [Fintype I] [DecidableEq I] [CharZero F]
    (hi : AlgebraicIndependent K (φ ∘ x)) (b : Module.Basis I E Ω[E⁄k]) :
    ∃ D : I → Derivation K F F, ∀ y : I → E,
      φ (b.det (fun i => dlog k (y i))) = jac D (fun i => φ (y i)) := by
  let d i := (b.coord i).compDer (KaehlerDifferential.D k E)
  choose D hd using fun i => lift φ K hk hg hi (d i)
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog k (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D k E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

end Transport

/-- From an infinite algebraically independent family, select many members
with differentiations killing an arbitrary finite set. -/
theorem select [CharZero F] (J : Type) [Countable J] [DecidableEq J]
    {u : ℕ → F} (hi : AlgebraicIndependent k u) {s : Set F} (hs : s.Finite) :
    ∃ (f : J → ℕ) (E : J → Derivation k F F),
      (∀ j, ∀ z ∈ s, ld (E j) z = 0) ∧
      (∀ j l, ld (E j) (u (f l)) = if j = l then 1 else 0) := by
  obtain ⟨d, hd⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => Finsupp.single i (u i))
  let S : Set ℕ := ⋃ z ∈ s, (d z).support
  have hS : S.Finite := hs.biUnion fun z _ => Finset.finite_toSet _
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  let g := Set.Infinite.natEmbedding Sᶜ hS.infinite_compl
  let f : J → ℕ := fun j => g (e j)
  have hf : Function.Injective f := Subtype.val_injective.comp (g.injective.comp he)
  refine ⟨f, fun j => (Finsupp.lapply (f j)).compDer d, ?_, ?_⟩
  · intro j z hz
    have hz' : f j ∉ (d z).support := fun h => (g (e j)).property (Set.mem_biUnion hz h)
    change d z (f j) / z = 0
    rw [Finsupp.notMem_support_iff.mp hz', zero_div]
  · intro j l
    change d (u (f l)) (f j) / u (f l) = _
    simp only [hd, Finsupp.single_apply, hf.eq_iff, @eq_comm _ l j]
    split
    · exact div_self (hi.ne_zero _)
    · exact zero_div _

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor norm over conjugates

A basis of Ω on a copy of K gives a nonzero alternating form `s`
on derivations (extend them and take the determinant of values on
the basis). Tensor norm down to the invariant field by multiplying
conjugate forms, and symmetrize by summing over the group so the
result takes values in the invariant field.

The output `exists_tensor` gives a nonzero multilinear map compatible
with all bounds from log charts, allowing a different chart on each
conjugate copy for local estimates. It takes as input any data of
fields and group action; applications to arithmetic limits follow later.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

local notation "T" => Derivation ℚ L L

section
open KaehlerDifferential

variable (E)

lemma extend_dlog (d : T) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]

end

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_LocalDeterminant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local determinant bound under algebraic extension

When applying the tangent slope bound to points over extensions of the
base field we encounter a loss from ramification. This is at most a
rank-one loss on the matrix of log derivatives, controlled by the value
of a base uniformizer in the GloballyValuedField limit. If the functions evaluated are
units, we save strictly: afterwards the value-group step gives the
correct discriminant cost with coefficient **one**.
-/

section

open KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)

include hw

variable {k : Type} [Field k] [Algebra k N]

variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]

theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)

/-- If the restrictions respect the dlog bound, so do the extensions. -/
theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1

theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul,
      add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh

/-- For a discrete restriction, there is a potential loss, but only in
a single direction. The inequality is strict for units. -/
theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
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

namespace Nondegenerate

variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp

variable [Fintype ι] [DecidableEq ι]

lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]

variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]

lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h

end Nondegenerate
end UltrametricSeminorm

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_Admissibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissibility of adelic metrics

The local bounds and determinant calculations integrate over the place space.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace AdelicMetric.Good

variable {m : AdelicMetric G E}

variable [FiniteDimensional K E] [Fintype ι]

open OAI.NumberTheory.Transcendence.Arith

lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb

lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_JacobianEnvelope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinant bounds via the LogJac upper envelope

The LogJac hypothesis controls Jacobian integrals with arbitrary local choices
among finitely many dlog-coordinate charts. We need a common upper envelope to
work with *all* dlog coordinates at once. Countability and monotone convergence
suffice (`LogJac.envelope_raw`).

To control tangent slopes we test against all dlogs at places with zero
step, and against dlogs of *units* at places with positive step.
`LogJac.detBound` proves that this choice works on all cotangent subspaces
spanned by exact differentials. The dlog isometry immediately lets us bound
determinants by exp(g + τ) where g is the envelope. The improvement to
exp(g) comes from the step condition and valuative residues; see `sharpen`
and `unit_of_lat_mem` below.
-/

section
noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

/-! ## Eliminating the step loss on a subspace -/

open KaehlerDifferential

variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]

variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

variable [Fintype ι]

variable [DecidableEq ι]

variable {E : IntermediateField k K}

variable [CharZero k]

open IntermediateField OAI.NumberTheory.Transcendence.Fields in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu', add_zero]

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentMetric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent metric

Here we build the tangent metric, assuming the determinant bound. It tests
dlogs of units, or all dlogs if the step is zero. A priori, supremal
seminorms over an infinite family might not even be finite; determinant
control is used to get adelicity. We also check closure of unit balls
under Lie bracket.
-/

section
noncomputable section

open MeasureTheory Module KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-! ## Denominator estimates -/

/-! ## Polar seminorm -/

lemma DetBound.exists_polar [CharZero K] [Countable K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∃ m : AdelicMetric G (Derivation k K K), ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v) := by
  have : Countable (Derivation k K K) := (finBasis K _).equivFun.injective.countable
  have : ∀ v, Nonempty (UltrametricSeminorm (G.abs v) (Derivation k K K)) := fun v =>
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => le_max_left _ _, fun _ _ => (mul_zero _).symm⟩⟩
  choose! m hm using fun v => GloballyValuedField.exists_polar (G := G) (τ := τ) (v := v) (k := k)
  choose r _ hr using h.lat_eval
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with v hv
  exact hm v fun d => ⟨_, hv d⟩

variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}

lemma IsPolar.test (hp : G.IsPolar τ v p) (d : Derivation k K K) (c : ℝ) :
    p d ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d x / x) ≤ c := by
  rw [hp d c]
  constructor
  · intro h x hx
    rw [← pair_dlog]
    exact h _ (lat_mem hx)
  · intro h ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, hx, rfl⟩ := hω
      rw [pair_dlog]; exact h x hx
    | zero => simpa using h 1 (.inr (map_one _))
    | add ω η _ _ h₁ h₂ =>
      rw [map_add]
      exact (G.nonarch v _ _).trans (max_le h₁ h₂)
    | smul a ω _ h₁ =>
      change G.abs v (pair d ((a : K) • ω)) ≤ c
      rw [map_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) a.property).trans h₁

variable {m : AdelicMetric G (Derivation k K K)}

lemma measurable_polar [Countable K] (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    (hτ : AEMeasurable τ G.μ) (d : Derivation k K K) :
    AEMeasurable (fun v => m v d) G.μ := by
  let s (x : K) := {v | τ v = 0 ∨ G.abs v x = 1}
  have hs (x : K) : NullMeasurableSet (s x) G.μ :=
    (nullMeasurableSet_eq_fun hτ (aemeasurable_const (b := 0))).union
      (nullMeasurableSet_eq_fun (G.aemeasurable x) (aemeasurable_const (b := 1)))
  let f x := (s x).indicator (fun v => G.abs v (d x / x))
  have hf x : AEMeasurable (f x) G.μ := (G.aemeasurable _).indicator₀ (hs x)
  refine (AEMeasurable.iSup hf).congr ?_
  filter_upwards [hm] with v hp
  have h x : f x v ≤ m v d := by
    unfold f
    by_cases hv : v ∈ s x
    · rw [Set.indicator_of_mem hv]
      exact (hp.test d _).mp le_rfl x hv
    · rw [Set.indicator_of_notMem hv]
      exact (m v).nonneg _
  refine le_antisymm (ciSup_le h) ((hp.test d _).mpr fun x hx => ?_)
  have hx' : f x v = G.abs v (d x / x) := Set.indicator_of_mem (show v ∈ s x from hx) _
  rw [← hx']
  exact le_ciSup (f := fun y => f y v) ⟨_, Set.forall_mem_range.mpr h⟩ x

lemma DetBound.good_polar [CharZero K] [Countable K]
    [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (hτ : AEMeasurable τ G.μ)
    (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v)) :
    m.Good where
  measurable := measurable_polar hm hτ
  bounded d := by
    obtain ⟨g, hg, hw⟩ := h.lat_eval d
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm, hw] with v hp hv using (hp d _).mpr hv
  lower l := by
    have := finite_differentials k K
    obtain ⟨ω, rfl⟩ := ((evalEquiv K Ω[K⁄k]).trans pair.dualMap).surjective l
    obtain ⟨_, _, _, _, b, hb⟩ := differential_basis k K
    obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
    obtain ⟨f, hf, hw⟩ := G.log_majorant (b.repr ω)
    refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
    filter_upwards [hm] with v hp d
    rw [Real.exp_add, mul_assoc]
    refine pair_bound b d ω (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((m v).nonneg _))
      (fun i => ?_) (hw v).2
    obtain ⟨a, ha, -, hx⟩ := hs v i
    have hy := (hp d _).mp le_rfl _ hx
    rw [map_smul, smul_eq_mul, map_mul] at hy
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right ha ((G.abs v).nonneg _)).trans hy

/-! ## Regularity -/

lemma IsPolar.strict (hp : G.IsPolar τ v p) (hnd : p.Nondegenerate) : p.Strict := by
  intro d hd c hc
  have pos := hnd.pos hd
  have near {s : ℝ} (hs : s < p d) : ∃ a, s < G.abs v a ∧ G.abs v a ≤ p d := by
    have hn := mt (hp d s).mpr hs.not_ge
    push Not at hn
    obtain ⟨ω, hω, ha⟩ := hn
    exact ⟨_, ha, (hp d _).mp le_rfl ω hω⟩
  obtain ⟨a, h₁, h₂⟩ := near (div_lt_self pos hc)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨a, h.ge, h.trans_lt (lt_mul_of_one_lt_left pos hc)⟩
  obtain ⟨b, h₃, h₄⟩ := near h
  have hc' := zero_lt_one.trans hc
  have ha := (div_pos pos hc').trans h₁
  let r := b / a
  have hr : 1 < G.abs v r := by rw [map_div₀, one_lt_div ha]; exact h₃
  have hr' : G.abs v r < c := by
    rw [map_div₀, div_lt_iff₀ ha]
    exact h₄.trans_lt ((div_lt_iff₀' hc').mp h₁)
  obtain ⟨z, h₅, h₆⟩ := near (div_lt_self pos hr)
  refine ⟨r * z, ?_⟩
  rw [map_mul]
  exact ⟨((div_lt_iff₀' (zero_lt_one.trans hr)).mp h₅).le,
    (mul_le_mul_of_nonneg_left h₆ ((G.abs v).nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hr' pos)⟩

lemma IsPolar.bracket (hp : G.IsPolar τ v p) (d e : Derivation k K K)
    (hd : p d ≤ 1) (he : p e ≤ 1) : p ⁅d, e⁆ ≤ 1 := by
  refine (hp.test _ 1).mpr fun x hx => ?_
  have comm : ⁅d, e⁆ x / x = d (e x / x) - e (d x / x) := by
    simp only [Derivation.commutator_apply, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv, smul_eq_mul]
    ring
  rw [comm]
  exact (G.localO v).sub_mem
    (hp.preserve d hd _ ((hp.test e 1).mp he x hx))
    (hp.preserve e he _ ((hp.test d 1).mp hd x hx))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentSlopeCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent slopes on a product-formula field

Transfer from LogJac to (co)tangent slopes via the first-integrals argument.
-/

section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry

/-- From LogJac transfer to the slope bound on the tangent space
(with the unit-dlog refinement at places with a counting step). -/
def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

variable [CharZero K] [FiniteDimensional K (Derivation k K K)]
  {m : AdelicMetric G (Derivation k K K)}

open Filter Topology in
lemma DetBound.deg_project [FiniteDimensional K U]
    (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (hb : ∀ i, f (b i) = D k K (t i)) :
    (m.sub (LinearMap.ker (project f))).deg ≤ m.deg := by
  classical
  obtain ⟨g, hg, hi, hd⟩ := h ht b f hf hb
  have hq := hm.quotient (project f) (project_onto hf)
  rw [hm.deg_ker_quotient (project f) (project_onto hf), le_add_iff_nonneg_right,
    hq.deg_eq b.dualBasis, neg_nonneg]
  refine (integral_mono_ae (hq.integrable_det _) hg ?_).trans hi
  filter_upwards [hd, hp, h.ae_close_basis, hq.ae_det_pos b.dualBasis]
    with v hv hp approx pos
  rw [Real.log_le_iff_le_exp pos]
  -- c → 1 from above
  have t1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (t1.pow (Fintype.card ι)).const_mul (Real.exp (g v))
  rw [one_pow, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨_, _, a, ha, hca⟩ := approx c hc
  exact quotient_det_estimate f hf hp b (Real.exp_nonneg _) hv a ha hca

lemma DetBound.deg_ker (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (S : Submodule K (Derivation k K K))
    (hS : ∀ d : Derivation k K K, d ∈ S ↔ ∀ i, d (t i) = 0) :
    (m.sub S).deg ≤ m.deg := by
  let W := Submodule.span K (Set.range (D k K ∘ t))
  let b : Basis ι K W :=
    Basis.span (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp ht)
  have hb (i) : W.subtype (b i) = D k K (t i) := by rw [Basis.span_apply]; rfl
  have := finite_differentials k K
  have val d i : project W.subtype d (b i) = d (t i) := by
    change pair d (W.subtype (b i)) = _
    rw [hb, pair_D]
  have eq : S = LinearMap.ker (project W.subtype) := by
    ext d
    rw [hS, LinearMap.mem_ker]
    constructor
    · exact fun hd => b.ext (fun i => (val d i).trans (hd i))
    · intro hd i
      rw [← val, hd]
      rfl
  rw [eq]
  exact h.deg_project hm hp ht b W.subtype W.injective_subtype hb

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry

theorem tangentBound_of_transfer
    (iso : DlogIsometry) (transfer : Foliation.Transfer) : TangentBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hs hj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hd : G.DetBound k τ := hj.detBound hs hk iso
  obtain ⟨m, polar⟩ := hd.exists_polar
  have good := hd.good_polar hs.meas polar
  refine ⟨m, good, transfer k K V G m good ?_
    (fun _ _ _ ht => hd.deg_ker good polar ht), ?_⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.preserve, hp.bracket⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.test⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Foliation_AlgebraicityCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slope criterion for algebraicity
-/

open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))


lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩

  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))


variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]

/-- Wronskian criterion for algebraicity. -/
lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap K (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ

  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w

    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this

end OAI.NumberTheory.Vojta.Geometry.Foliation
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_PositivePart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The positive part

Constructs the Harder–Narasimhan cut at zero of a space with an adelic metric.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}


namespace AdelicMetric.Good

variable {m : AdelicMetric G E} [FiniteDimensional K E]

lemma deg_quotient_sub [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (T : Submodule K F) :
    (m.sub (T.comap f)).deg =
      (m.sub (LinearMap.ker f)).deg + ((m.quotient f hf).sub T).deg := by
  let S := T.comap f
  have hi : LinearMap.ker f ≤ S := fun x hx => show f x ∈ T by simp [LinearMap.mem_ker.mp hx]
  let g : S →ₗ[K] T := f.restrict (fun _ hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex : Function.Exact (Submodule.inclusion hi) g := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x.1, show f x.1 = 0 from congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have hq : (m.sub S).quotient g hg = (m.quotient f hf).sub T := by
    funext v
    apply UltrametricSeminorm.ext
    intro y
    apply le_antisymm
    · rcases y with ⟨y, hy⟩
      apply (m v).le_quotient (G.nonarch v) f hf (y := y)
      rintro x rfl
      exact (m.sub S v).quotient_le (G.nonarch v) g hg ⟨x, hy⟩
    · apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) f hf x
  change (m.sub S).deg = _
  rw [(hm.sub S).deg_exact (Submodule.inclusion hi) g (Submodule.inclusion_injective _) hg hex,
    hq]
  rfl

lemma supermodular (hm : m.Good) (S T : Submodule K E) :
    (m.sub S).deg + (m.sub T).deg ≤ (m.sub (S ⊔ T)).deg + (m.sub (S ⊓ T)).deg := by
  let U := S.map T.mkQ
  let g : S →ₗ[K] U := T.mkQ.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let i : ↥(S ⊓ T) →ₗ[K] S := Submodule.inclusion inf_le_left
  have hex : Function.Exact i g := by
    intro x
    constructor
    · intro h
      have hx : T.mkQ x.1 = 0 := congrArg Subtype.val h
      have hT : x.1 ∈ T := by simpa using hx
      exact ⟨⟨x.1, x.2, hT⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (show T.mkQ y.1 = 0 by simpa using y.2.2)
  have hd := hm.deg_quotient_sub T.mkQ T.mkQ_surjective U
  have hU : U.comap T.mkQ = S ⊔ T := by
    rw [show U = S.map T.mkQ from rfl, Submodule.comap_map_eq, T.ker_mkQ]
  -- rewrite value without dependent type trouble
  let d (V : Submodule K E) := (m.sub V).deg
  change d _ = d _ + _ at hd
  rw [hU, T.ker_mkQ] at hd
  have hi := (hm.sub S).deg_exact i g (Submodule.inclusion_injective _) hg hex
  change d S = d (S ⊓ T) + _ at hi
  have hle := ((hm.quotient T.mkQ T.mkQ_surjective).sub U).deg_le
    ((hm.sub S).quotient g hg) (Filter.Eventually.of_forall fun v y => by
      apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) T.mkQ T.mkQ_surjective x)
  change d S + d T ≤ d (S ⊔ T) + d (S ⊓ T)
  linarith

/-- The positive-slope part. -/
lemma posPart_exists (hm : m.Good) :
    ∃ S : Submodule K E, (∀ U : Submodule K E, (m.sub U).deg ≤ (m.sub S).deg) ∧
      (∃ r : ℝ, 0 < r ∧ (m.sub S).MinGE r) ∧
      (m.quotient S.mkQ S.mkQ_surjective).MaxLE 0 := by
  have hw : WellFounded (fun a b : Submodule K E => a < b) :=
    Subrelation.wf (r := fun a b : Submodule K E => finrank K a < finrank K b)
      (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
      (measure (fun a : Submodule K E => finrank K a)).wf
  obtain ⟨S, hmax, δ, hδ, hlt⟩ :=
    lattice hw wellFounded_gt (fun S => (m.sub S).deg) hm.supermodular
  refine ⟨S, hmax, ⟨δ / ((finrank K S : ℝ) + 1), by positivity, fun T => ?_⟩, fun U => ?_⟩
  · rw [hm.deg_sub_sub S T]
    rcases (S.map_subtype_le T).eq_or_lt with he|he
    · have hn := LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype S.injective_subtype)
      rw [he] at hn
      have hd : (m.sub (T.map S.subtype)).deg = (m.sub S).deg :=
        congrArg (fun z => (m.sub z).deg) he
      rw [hd, hn, sub_self, mul_zero, sub_self]
    · refine le_trans ?_ (show δ ≤ _ by linarith [hlt _ he])
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [show (0 : ℝ) ≤ finrank K T by positivity]
  · have h := hm.deg_quotient_sub S.mkQ S.mkQ_surjective U
    have hd : (m.sub (LinearMap.ker S.mkQ)).deg = (m.sub S).deg :=
      congrArg (fun z => (m.sub z).deg) S.ker_mkQ
    rw [hd] at h
    rw [zero_mul]
    linarith [hmax (U.comap S.mkQ)]

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Foliation_SlopeTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope transfer via algebraic foliations
-/

noncomputable section
open MeasureTheory Module Function

namespace OAI.NumberTheory.Vojta.Geometry

namespace Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))


variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))

include h hm hv in
lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst

    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val


end Foliation

open Foliation

theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TensorReduction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Reduction of the explicit tensor bound to:
* A multilinear slope inequality.
* Local log differential comparison (encapsulated here as the reduction to
  the first-integrals statement).
-/

namespace OAI.NumberTheory.Vojta.Geometry

theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable [FiniteDimensional K E]

lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)

lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring

end Flag

open Filter Topology

theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentTensorBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Tensor bound from invariant theory and dlog isometry.
-/

namespace OAI.NumberTheory.Vojta.Geometry

theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TensorValuation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor valuation estimate

We apply the Vojta library's slope tensor bound over the invariant field L of a
packet of conjugates. A globally valued field on E must satisfy LogJac over ℚ on restriction
to L. `Covers` gives purely local conditions for a price p to pay for
a given chart. The conclusion `pay` states that any system of costs
covering all copies must have nonnegative average for at least one copy.

Adapted from `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Packet

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian _root_.MeasureTheory

variable {G K I : Type} [Group G] [Field K] (W : Packet G K)
local notation "inc" => algebraMap (Packet.L W) (Packet.E W)

section Spot

variable (w : AbsoluteValue W.E ℝ) (hw : IsNonarchimedean w) (τ : ℝ) (g : G)

include hw in
lemma ball_integral {d} (hd : d ∈ W.ball w τ)
    (z) (hz : w (inc z) ≤ 1) :
    w (extend W.E d (KaehlerDifferential.D ℚ W.E (inc z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : w (inc y) = 1) : w (inc (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : w (inc (z + 1)) = 1 := by
    rw [map_add, map_one, hw.add_eq_right_of_lt, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1

include hw

lemma spot [Fintype I] [DecidableEq I] [Finite G] (nonneg : 0 ≤ τ)
    (gap : ∀ z, Real.log (w (inc z)) ≤ 0 ∨ τ ≤ Real.log (w (inc z)))
    (triv : ∀ q, w (algebraMap ℚ W.E q) ≤ 1)
    {x : I → K} (hx : ∀ i, x i ≠ 0) {p} (hp : W.Covers w τ g x p)
    (d : I → Derivation ℚ W.L W.L) (hd : ∀ i, d i ∈ W.ball w τ) :
    w (logdet d (fun i => W.θ g (x i))) ≤ Real.exp p := by
  have hn := Real.one_le_exp hp.1
  rcases nonneg.eq_or_lt with hτ | hτ
  · -- Logarithmic case
    refine le_trans ?_ hn
    apply DlogIsometry.det_log w hw W.L dlogIsometry triv
    intro i z
    rw [extend_dlog]
    exact hd i z (.inl hτ.symm)

  have integ i := W.ball_integral w hw τ (hd i)
  by_cases clean : ∀ a, Real.log (w (tests (fun h i => W.θ h (x i)) a)) = 0
  · -- Étale case
    have hunit h i : w (W.θ h (x i)) = 1 :=
      W.unit w _ (clean (.inl (h, i))) ((map_ne_zero _).mpr (hx i))
    refine le_trans ?_ hn
    apply DlogIsometry.det_etale w hw W.L _ integ _ (hunit g)
    intro i
    apply DlogIsometry.orbit_etale w hw W.L G (fun z => (W.fixed z).mp)
    · intro h
      rw [W.smul_θ, hunit]
    · intro h
      rw [W.smul_θ]
      exact fun hne => W.unit w _ (clean (.inr (g, h * g, i))) (sub_ne_zero.mpr hne)

  -- Discrete uniformizer case
  obtain ⟨⟨t, he⟩, pay, round⟩ := hp.2 hτ clean
  have ht : 0 < w (inc t) := lt_of_le_of_ne (w.nonneg _) (by
    intro h
    rw [← h, Real.log_zero] at he
    exact (neg_neg_of_pos hτ).ne he.symm)
  have hlt : w (inc t) < 1 := (Real.log_neg_iff ht).mp (he ▸ neg_neg_of_pos hτ)
  have bounds := DlogIsometry.det_discrete w hw W.L dlogIsometry triv t ht hlt
    (W.powers w τ hτ gap he ht) _ integ (fun i => W.θ g (x i))
  rw [← Real.exp_log ht, he, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ i, Real.log (w (W.θ g (x i))) = 0
  · rcases le_or_gt (w (logdet d (fun i => W.θ g (x i)))) 0 with h|h
    · exact h.trans (Real.exp_pos _).le
    have hs := bounds.2 fun i => W.unit w _ (hu i) ((map_ne_zero _).mpr (hx i))
    apply (Real.log_le_iff_le_exp h).mp
    refine round _ ?_ ((Real.log_lt_iff_lt_exp h).mpr hs)
    intro h fix
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun i => fix (x i))
  · obtain ⟨i, hi⟩ := not_forall.mp hu
    exact bounds.1.trans (Real.exp_le_exp.mpr (pay i hi))

end Spot

/-- The global covering estimate. -/
theorem pay [Finite G] [CharZero K] {V A : Type} [MeasurableSpace V]
    (P : GloballyValuedField W.E V) (τ : V → ℝ)
    (triv : ∀ v q, P.abs v (algebraMap ℚ W.E q) ≤ 1)
    (hs : (ArithmeticLimit.restrict P inc).Steps τ)
    (hj : (ArithmeticLimit.restrict P inc).LogJac ℚ τ)
    [Fintype I] [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (C : G → V → ℝ)
    (hint : ∀ g, Integrable (C g) P.μ)
    (hC : ∀ g v, ∃ a,
      W.Covers (P.abs v) (τ v) g (f a) (C g v + Real.log (P.abs v (W.θ g (J a))))) :
    ∃ g, 0 ≤ ∫ v, C g v ∂P.μ := by
  let := Fintype.ofFinite G
  by_contra! neg
  have hneg : (∫ v, ∑ g, C g v ∂P.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => neg g) Finset.univ_nonempty

  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  let R := ArithmeticLimit.restrict P inc
  have tr v q : R.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change P.abs v (inc _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact triv v q
  have := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.finite_der W.L W.E
  refine hneg.not_ge (tensorBound InvariantTheory.tensorPrinciple dlogIsometry W.L V ℚ R τ
    (.of_forall tr) hs hj _ m hm _ (integrable_finsetSum _ (fun g _ => hint g)) ?_)
  filter_upwards [hs.nonneg, hs.discrete] with v nonneg gap
  refine localBound (P.abs v) (P.nonarch v) (W.ball (P.abs v) (τ v)) (fun g => C g v)
    (fun g => ?_)
  obtain ⟨a, hp⟩ := hC g v
  refine ⟨a, fun d hd => (W.spot (P.abs v) (P.nonarch v) (τ v) g nonneg gap
    (triv v) (hf a) hp d hd).trans_eq ?_⟩
  rw [Real.exp_add, Real.exp_log ((P.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end OAI.NumberTheory.EffectiveVojta.Transfer.Packet
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Mv
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

@[mk_iff mvSize_iff] structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

/-! ## Reindexing -/

/-! ## Products -/

/-! ## Determinants -/

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

instance instAddCommGroupWithOne [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where

instance instNonUnitalNonAssocRing [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where

instance instNonAssocRing [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where

instance instNonUnitalRing [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where

instance instCommMonoidWithZero [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where

/-! ## Maps -/

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

instance instAdditiveProdProd [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Data
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repModQuot _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSubmodule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard representations and tasks

Products and dependent pairs componentwise; subtypes via ambient;
lists via length and indexed access.

`enumerate α` asks for a description of a type as effectively enumerable.
It supports semidecidable existential quantification and search.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v
variable {α : Type u} {β : Type v}

instance repFinset [ERep α] : ERep (Finset α) :=
  .via Finset.val

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_ModuleDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repModQuot _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSubmodule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective modules

* `moduleOps` concerns operations on the module; not the scalars.
* `basisData` produces a finite basis with both the vectors and the
  coordinate decomposition map effective.
* `vectorData` for vector spaces: both of these, plus deciding equality.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

open Module

noncomputable section

universe u v w

section

variable {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] [ERep M] [ERep N]
    (σ : R →+* S) {τ : S →+* R}

instance repLinearEquiv [RingHomInvPair σ τ] [RingHomInvPair τ σ] :
    ERep (LinearEquiv (σ' := τ) σ M N) :=
  .via fun f => (⇑f, ⇑f.symm)

end

end
end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_QuotDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Representations for maps, submodules, quotients and localizations

`ERep` for a `Submodule` is via a list of generators (so in particular only
fg submodules can be represented). Operations on quotient modules or rings
typically do not require this data.

`ERep` for a `RingHom` is via the underlying function. This does not in
itself provide any effective control of finite presentations; when working
with a finitely presented ring extension we may also need a list of generators
and relations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S M : Type*}

instance repLocalization [CommMonoid M] [ERep M] (s : Submonoid M) :
    ERep (Localization s) :=
  .image fun p : M × s => Localization.mk p.1 p.2

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Actions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

section
variable [X.Scalar R]

instance moduleHTower [X.Scalar S] [SMul R S] [IsScalarTower R S (X.E i)] :
    IsScalarTower R S (X.H i) where
  smul_assoc r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_assoc r s x]

end

attribute [local instance] scalarInt

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Shift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

/-! ## Shift -/

variable {n : ℤ}

namespace shift

instance instSubsingletonCarrierEOfHAddInt [Subsingleton (X.E (i+n))] : Subsingleton ((X.shift n).E i) :=
  inferInstanceAs (Subsingleton (X.E (i+n)))

end shift

/-! ## Shift of pairings -/

/-! ## Isomorphisms -/

/-! ## Canonical isos of shifts -/

open shift

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

namespace prod

instance instSubsingletonCarrierE [Subsingleton (X.E i)] [Subsingleton (Y.E i)] :
    Subsingleton ((X.prod Y).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end prod

/-! ## Products -/

variable {ι : Type*}

namespace pi

variable {X : ι → Cx.{u}}

instance instSubsingletonCarrierE [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((pi X).E i) :=
  ⟨fun _ _ => ext (fun _ => Subsingleton.elim _ _)⟩

end pi

/-! ## Single -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Fiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← Hom.comm]` to normalize
d after maps (thus absorbing reindex).
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

/-! ## Homotopy -/

/-! ## Fiber of a map -/

namespace fiber

variable {f : X ⟶ₖ Y}

instance instSubsingletonCarrierEOfHSubIntOfNat [Subsingleton (X.E i)] [Subsingleton (Y.E (i-1))] :
    Subsingleton ((fiber f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-! ## Fiber maps -/

/-! ## Fiber sequence -/

end fiber

/-! ## One-sided pairings -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Deligne_SnPair
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.Cart.instIsIsoSchemeHom _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instIsIsoProdMap _root_.AlgebraicGeometry.SFT.instIsNoetherianX _root_.AlgebraicGeometry.SFT.instLocallyNoetherian _root_.AlgebraicGeometry.SFT.instReflectsColimitsOfSizeSchemeForget _root_.AlgebraicGeometry.SFT.smooth_fst _root_.AlgebraicGeometry.SFT.smooth_snd _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instIsProjectiveFstScheme _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsProjectiveOfIsIsoScheme _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Category of good pairs -/
section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Smooth projective scheme over `S` equipped with a good boundary and a chosen
open complement. The labels are ordered for writing residue isomorphisms;
morphisms need not respect labels. -/
structure SnPair (S : Scheme.{0}) where
  bar : SFT S
  Label : Type
  [labelOrder : LinearOrder Label]
  D : Label → bar.X.IdealSheafData
  snc : bar.π.SNC D
  [projective : IsProjective bar.π]
  U : SFT S
  j : U ⟶ bar
  [openImm : IsOpenImmersion j.hom]
  range : ∀ x, x ∈ Set.range j.hom ↔ ∀ i, x ∉ (D i).support

namespace SnPair

attribute [instance] labelOrder projective openImm

variable {S : Scheme.{0}} {X Y Z : SnPair S}

instance instIsProperπBar (X : SnPair S) : IsProper X.bar.π := IsProjective.isProper _
instance instSmoothπBar (X : SnPair S) : Smooth X.bar.π := X.snc.smooth
instance instSmoothπU (X : SnPair S) : Smooth X.U.π := by rw [← X.j.over]; infer_instance
instance instFiniteLabel (X : SnPair S) : Finite X.Label := X.snc.finite

end SnPair
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.After.instStages _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodAfterAfterOfStages _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsomorphismsScheme
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

section Stages

end Stages

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

end Tower

instance instSpreadsMinMorphismPropertyScheme (P Q : MorphismProperty Scheme.{u}) [Spreads P] [Spreads Q] :
    Spreads (P ⊓ Q) where
  eventually hf hl hp := (hf.spread P hl hp.1).and (hf.spread Q hl hp.2)

instance instSpreadsQuasiCompact : Spreads @QuasiCompact where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsQuasiSeparated : Spreads @QuasiSeparated where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsLocallyOfFinitePresentation : Spreads @LocallyOfFinitePresentation where
  eventually _ hl _ := .of_forall hl

instance instSpreadsLocallyOfFiniteType : Spreads @LocallyOfFiniteType where
  eventually _ _ _ := .of_forall fun _ => inferInstance

instance instSpreadsIsFP : Spreads @IsFP where
  eventually _ _ _ := .of_forall fun _ => .mk

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_BasicFacts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsomorphismsScheme
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic approximation theorems: interface -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Spread
universe u

namespace BasicFacts

instance instSpreadsIsIsoScheme [BasicFacts.{u}] : Spreads (@IsIso Scheme.{u} _) := iso

instance instSpreadsMonoScheme [BasicFacts.{u}] : Spreads (@Mono Scheme.{u} _) := mono

end BasicFacts

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Rings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodWithTopFinsetAlg _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct limits of rings and corresponding towers -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

namespace RingTower

end RingTower

namespace Tower

variable (X : Tower I)

instance instGoodGammaOfStagesOfGood [OrderTop I] [Stages I] [X.Good] : X.gamma.Good where
  surj x := by
    obtain ⟨i, a, h⟩ := exists_appTop_π_eq_of_isLimit _ _ X.isLimit x
    exact ⟨_, i.unop.2, a, h.symm⟩
  inj {i} hi a b h := by
    obtain ⟨j, f, e⟩ := exists_appTop_map_eq_zero_of_isLimit _ _ X.isLimit
      (i := .op ⟨i, hi⟩) (a - b) (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rw [map_sub] at e
    exact ⟨_, j.unop.2, leOfHom f.unop, sub_eq_zero.mp e⟩

end Tower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Fallback
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low-priority fallback instances for sheaf constructors

Typeclass synthesis may (for instance) fail to find the instance for
`CommRing (RingSh.stalk ?R p)` on `ModSh.stalk (RingSh.self R) p`, even
though the latter reduces to the former with the evident `?R = R`. This
can arise when `R` is an `implicit_reducible` definition and reduces to
a constructor during unification at instance transparency. The low-priority
fallbacks here re-register instances with syntactic variants of the
projection paths, so that unification gets a chance to learn the structure
parameters before reducing projections.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace ModSh.ProjectionFallback

variable {R : RingSh S} (M : ModSh R)

@[reducible]
instance (priority := 10) instAddCommGroupCarrierStalkToAbSh (p : S.pt) : AddCommGroup (M.toAbSh.stalk p) := M.instAddCommGroup p
@[reducible]
instance (priority := 10) instModuleStalkCarrierStalkToAbSh (p : S.pt) : Module (R p) (M.toAbSh.stalk p) := M.instModule p
instance (priority := 10) instAdditiveCarrierStalkToAbShSheets : M.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) instHasSMulStalkCarrierStalkToAbShSheetsSheets : R.sheets.HasSMul M.toAbSh.sheets := inferInstance

end ModSh.ProjectionFallback

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

namespace Isomorphic

instance instTrans : Trans Isomorphic Isomorphic (@Isomorphic X _ R) := ⟨trans⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_SectionCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial coordinates for the ring of sections on an affine chart -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
universe u v
variable {X : Scheme.{u}} {U : X.Opens} {s : X.Raw}

/-- Section corresponding to a raw assignment on U. -/
def Corr (s : X.Raw) (t : Γ(X, U)) : Prop :=
  ∀ x hx, X.germOs U x hx t = s x

open MvPolynomial

end OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Linear
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

instance instHasScalarConst (S : Site) (X : Type*) [SMul K X] : (const S X).HasScalar K where
  map _ := map_const S _

instance instHasScalarPtPullSheets (f : Geom R S) [∀ p, SMul K (A p)] [a.HasScalar K] :
    (f.pullSheets a).HasScalar K where
  map r := f.pull_map (a.map_scalar r)

end Sheets

variable [Ring K] [Ring L] [Ring M]

namespace AbSh

variable (A : AbSh S)

instance instScalarConstOfModule (S : Site) (X : Type*) [AddCommGroup X] [Module K X] :
    (const S X).Scalar K where
  inst _ := (inferInstance : Module K X)
  map r := (Sheets.const S X).map_scalar r

instance instScalarPullAb (f : Geom R S) [A.Scalar K] : (f.pullAb A).Scalar K where
  inst p := (inferInstance : Module K (A.stalk (f p)))
  map r := f.pull_map (A.sheets.map_scalar r)

end AbSh

namespace CxSh

section

variable (A : CxSh S)

instance instScalarTermOfScalar [h : A.Scalar K] (i : ℤ) : (A.term i).Scalar K where
  inst p := (inferInstance : Module K ((A.stalk p).E i))
  map := h.map i

instance instScalarConstOfScalar (S : Site) (X : Cx) [X.Scalar K] : (const S X).Scalar K where
  scalar _ := (inferInstance : X.Scalar K)
  map i r := (Sheets.const S (X.E i)).map_scalar r

variable [A.Scalar K]

instance instScalarPullCx (f : Geom R S) : (f.pullCx A).Scalar K where
  scalar p := (inferInstance : (A.stalk (f p)).Scalar K)
  map i r := f.pull_map ((A.sheets i).map_scalar r)

end

end CxSh


end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable [∀ p, AddCommGroup (A p)]

variable [ha : a.Additive]

variable {D : T.pt → Type*} {d : Sheets D}

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance instHasScalarPushPushSheets : (f.pushSheets a).HasScalar K where
  map r := T.assoc_map (f.pushSetsPre a)
    (fun U (s : (f.over U).Hom a) => f.pushGerm_good (r • s))

end

instance scalarPushAb {K : Type*} [Ring K] (A : AbSh S) [A.Scalar K] :
    (f.pushAb A).Scalar K where
  inst q := (inferInstance : Module K (f.Push A.sheets q))
  map r := (f.pushSheets A.sheets).map_scalar r

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_AlgebraicPoint_FieldOfDefinition
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

/-- Extension-valued points by the functor of points. "Alg" is mnemonic
for intended use (algebraic extensions), not a restriction. -/
def AlgPoint {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (Ω : Type) [Field Ω] [Algebra K Ω] :=
  {x : X.pt Ω // x.hom ≫ π = Sp.map (algebraMap K Ω)}

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

abbrev support : X := x.val.support

lemma liesOver : π.pt x.val = Sp.pt (algebraMap K Ω) :=
  Scheme.pt.ext x.property

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
end
end
end


