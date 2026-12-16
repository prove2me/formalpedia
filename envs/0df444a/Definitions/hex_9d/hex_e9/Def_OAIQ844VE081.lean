-- Prove2me | Definitions.hex_9d.hex_e9.Def_OAIQ844VE081
-- name    : OAIQ844VE081
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:52.126458+00:00
-- url     : https://prove2.me/theorems/9de992e6-e979-5bfa-b5fc-36c7c586423c
-- title:
--   Definitions bundle OAIQ844VE081 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 494 declarations of OpenAI's Lean: 63 definitions, 14 inductive types or structures, 4 instances and 413 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1311`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1561`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1837`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_868`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_874`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_919`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_961`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_969`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_998`, `OAI.NumberTheory.Transcendence.Deep.Crys.Base`, `OAI.NumberTheory.Transcendence.Deep.Crys.Base.Hom`, `OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk`, `OAI.NumberTheory.Transcendence.Deep.Crys.Base.ofScal`, `OAI.NumberTheory.Transcendence.Deep.Crys.Base.standard`, `OAI.NumberTheory.Transcendence.Deep.Crys.Data`, `OAI.NumberTheory.Transcendence.Deep.Crys.Data.base`, `OAI.NumberTheory.Transcendence.Deep.Crys.Data.map`, `OAI.NumberTheory.Transcendence.Diff.wedge`, `OAI.NumberTheory.Transcendence.DiffSh.IsConst`, `OAI.NumberTheory.Transcendence.DiffSh.IsLogConst`, `OAI.NumberTheory.Transcendence.LineBundle.coeff`, `OAI.NumberTheory.Transcendence.LogSch.DivisorFacts`, `OAI.NumberTheory.Transcendence.LogSch.Hom.stalkMap`, `OAI.NumberTheory.Transcendence.LogSch.IsMod`, `OAI.NumberTheory.Transcendence.LogSch.frob`, `OAI.NumberTheory.Transcendence.LogSch.ofDivisors`, `OAI.NumberTheory.Transcendence.LogSch.ofDivisorsMap`, `OAI.NumberTheory.Transcendence.LogSch.ofDivisorsMatch`, `OAI.NumberTheory.Transcendence.LogSch.ofGenerator`, `OAI.NumberTheory.Transcendence.LogSch.ofOne` and 37 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_LabelBounds`, `Transcendence_Deep_Frob_LogStalk`, `Transcendence_Deep_Frob_Scheme`, `Transcendence_Deep_TraySh_PLDiagram`, `Transcendence_Deep_TraySh_PLDiagramGeom`, `Transcendence_Deep_TraySh_PLExtra`, `Transcendence_Geo_Log_Chart`, `Transcendence_Geo_Log_DiffSh`, `Transcendence_Geo_Log_DivisorProof`, `Transcendence_Geo_Log_DivisorSpec`, `Transcendence_Geo_Log_Divisors`, `Transcendence_Geo_Log_SNCDivisors`, `Transcendence_Geo_Log_Wedge`, `Transcendence_Geo_ModSh_BC`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_Proj_LineBC`, `Transcendence_Geo_QC_Push`, `Transcendence_Geo_Resolution_Algorithm`, `Transcendence_Geo_Resolution_Axis`, `Transcendence_Geo_Resolution_Border`, `Transcendence_Geo_Resolution_Bound`, `Transcendence_Geo_Resolution_Bounded`, `Transcendence_Geo_Resolution_Clean`, `Transcendence_Geo_Resolution_Coefficient`, `Transcendence_Geo_Resolution_Companion`, `Transcendence_Geo_Resolution_Contact`, `Transcendence_Geo_Resolution_Derivative`, `Transcendence_Geo_Resolution_Disjoint`, `Transcendence_Geo_Resolution_Extraction`, `Transcendence_Geo_Resolution_Family`, `Transcendence_Geo_Resolution_Filtration`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Horizontal`, `Transcendence_Geo_Resolution_Journey`, `Transcendence_Geo_Resolution_Lift`, `Transcendence_Geo_Resolution_Main`, `Transcendence_Geo_Resolution_Modulo`, `Transcendence_Geo_Resolution_Move`, `Transcendence_Geo_Resolution_Order`, `Transcendence_Geo_Resolution_Output`, `Transcendence_Geo_Resolution_Probe`, `Transcendence_Geo_Resolution_Problem`, `Transcendence_Geo_Resolution_Run`, `Transcendence_Geo_Resolution_Scene`, `Transcendence_Geo_Resolution_SceneBorder`, `Transcendence_Geo_Resolution_Simple`, `Transcendence_Geo_Resolution_Spread`, `Transcendence_Geo_Resolution_Start`, `Transcendence_Geo_Resolution_Strip`, `Transcendence_Geo_Resolution_Vertical`, `Transcendence_Geo_Resolution_Wall`, `Transcendence_Geo_SmoothCharts`, `Transcendence_MumfordTate_A_Boundary`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Vojta_Geometry_ArithmeticJacobian_FunctionField`, `Vojta_Geometry_Birational_Existence`, `Vojta_Geometry_Birational_ResolutionCriteria`, `Vojta_Geometry_LineBundle_RationalSections`, `Vojta_Geometry_Logarithmic_AffineChart`, `Vojta_Geometry_Logarithmic_CanonicalComparison`, `Vojta_Geometry_Logarithmic_Chart`, `Vojta_Geometry_Logarithmic_Cotangent`, `Vojta_Geometry_Logarithmic_CrossingsDescent`, `Vojta_Geometry_Logarithmic_Discrepancy`, `Vojta_Geometry_Logarithmic_LogCotangent`, `Vojta_Geometry_Logarithmic_Monomial`, `Vojta_Geometry_Logarithmic_PerfectField`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_Logarithmic_RegularParameters`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Logarithmic_SmoothDifferentials`, `Vojta_Geometry_Logarithmic_Volume`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE052`, `OAIQ844VE054` and `OAIQ844VE057` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE105`, `OAIQ844VE106`, `OAIQ844VE109`, `OAIQ844VE110`, `OAIQ844VE111` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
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
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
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
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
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
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_b2.hex_e6.Def_OAIQ844VE043
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_9f.hex_88.Def_OAIQ844VE052
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
import Definitions.hex_1c.hex_59.Def_OAIQ844VE057

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_347 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec70991_6921_1_193 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_645 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_127)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_127)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_127) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_347 I A C ec70991_6921_1_127 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_659 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_265 r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec70991_6921_1_333 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_868 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_843

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_874 :
    Nat :=
  ec70991_6921_1_868 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_919 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_49

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_961 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_919

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_969 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_154

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_998 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_175

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1050 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_317

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1082 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_408

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1103 :
    Nat :=
  Nat.mul (nat_lit 20) ec70991_6921_1_1082

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1104 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_514

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1114 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 ec70991_6921_1_133 ec70991_6921_1_999 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1121 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1122 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1134 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_594

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1172 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_638

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1190 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_670

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1226 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_721

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1276 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_750

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1291 :
    Nat :=
  ec70991_6921_1_868 ec70991_6921_1_791

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1311 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1276

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1561 :
    Nat :=
  Nat.add ec70991_6921_1_998 ec70991_6921_1_1050

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1837 :
    Nat :=
  Nat.add ec70991_6921_1_1311 ec70991_6921_1_1291

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1862 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 ec70991_6921_1_85 ec70991_6921_1_463 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 ec70991_6921_1_85 ec70991_6921_1_665 ec70991_6921_1_463 ec70991_6921_1_1114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2205 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) d t :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2206 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2212 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2203 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2203 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2317 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_843 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35472) ec70991_6921_1_843 (ec70991_6921_1_2290 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2335 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2316 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2316 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2449 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) ec70991_6921_1_279 (ec70991_6921_1_2148 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2205 r I A C ec70991_6921_1_279 (ec70991_6921_1_944 r I A C) (ec70991_6921_1_2148 r I A C) (ec70991_6921_1_2206 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2478 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70991_6921_1_133 ec70991_6921_1_999 (Nat.add ec70991_6921_1_479 ec70991_6921_1_669) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_665 (nat_lit 0) (ec70991_6921_1_172 ec70991_6921_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_6921_1_1117) (ec70991_6921_1_1121 ec70991_6921_1_85 ec70991_6921_1_665 ec70991_6921_1_463 ec70991_6921_1_1114) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1117 ec70991_6921_1_479 ec70991_6921_1_669 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_6921_1_1117 ec70991_6921_1_336 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_6921_1_1117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_6921_1_1117) (ec70991_6921_1_1122 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_6921_1_1862) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_6921_1_1117 ec70991_6921_1_261 ec70991_6921_1_665 ec70991_6921_1_350 ec70991_6921_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1117 ec70991_6921_1_155 ec70991_6921_1_214 (nat_lit 10) (ec70991_6921_1_1121 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_6921_1_1862)) (ec70991_6921_1_1122 ec70991_6921_1_85 ec70991_6921_1_665 ec70991_6921_1_463 ec70991_6921_1_1114) ec70991_6921_1_921))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2480 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_665 n ec70991_6921_1_2478 (ec70991_6921_1_328 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2484 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_193 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec70991_6921_1_193 I A C) (ec70991_6921_1_2480 r n I ec_h0 A ec_h1 C h) (ec70991_6921_1_284 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2554 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) ec70991_6921_1_189 (ec70991_6921_1_2029 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2205 r I A C ec70991_6921_1_189 (ec70991_6921_1_1546 r I A C) (ec70991_6921_1_2029 r I A C) (ec70991_6921_1_2449 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2564 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) ec70991_6921_1_135 (ec70991_6921_1_1208 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2205 r I A C ec70991_6921_1_135 (ec70991_6921_1_1843 r I A C) (ec70991_6921_1_1208 r I A C) (ec70991_6921_1_2554 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2572 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206560) ec70991_6921_1_434 (ec70991_6921_1_2195 r I A C) ec70991_6921_1_30 ec70991_6921_1_438 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2205 r I A C ec70991_6921_1_30 (ec70991_6921_1_934 r I A C) ec70991_6921_1_438 (ec70991_6921_1_2564 r I A C)

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_LogStalk
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks on log schemes -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace LogSch

variable {S T U : LogSch}

/-- Stalk with pre-log ring API. Definitionally `S.PL.stalk x`.
The unfolded type name here can help synthesis of the `CommRing` instance. -/
abbrev stalk (S : LogSch) (x : S.X) : PLRing :=
  { A := S.X.Os x
    log := S.log.stalk x }

namespace Hom

abbrev stalkMap (f : S ⟶ T) (x : S.X) : (T.stalk (f.hom x)).Hom (S.stalk x) :=
  f.pl.stalk x

end Hom
end LogSch

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Chart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord.basis_apply _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.term_shift _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.comp_term _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.id_term _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts on log schemes

We use "chart" in a permissive sense: a morphism from a pre-log ring B
to global sections. In particular we reserve "strict chart" for when
this actually generates the log structure with no extra relations
(after logification).

`c : LogSch.Chart B S` has a classifying scheme morphism
`c.geom : S.X ⟶ Sp B.A`. We prove the universal property of
`LogSch.affine B`, or more generally any strict chart with
`c.geom` an isomorphism.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace PLRingSh

variable {X : Site} {Y : Site} {Z : Site}

namespace Chart

variable {A : PLRing} {B : PLRing} {C : PLRing}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

variable (c : Chart B P)

lemma IsStrict.pre {c : Chart B P} (hc : c.IsStrict) {u : A.Hom B}
    (h : u.log.IsStrict) : (c.pre u).IsStrict :=
  fun p => (hc p).comp h

lemma IsStrict.post {c : Chart B P} (hc : c.IsStrict) {φ : P.Map Q f}
    (h : φ.log.IsStrict) : (c.post φ).IsStrict :=
  fun p => (h p).comp (hc (f p))

lemma map_apply (m : B.M) (p : X.pt) : c.map m p = (c.stalk p).map m := rfl

end Chart

end PLRingSh

variable {S T U : LogSch}

namespace PLRingSh.Chart

section
variable {A : PLRing} {B : PLRing}

lemma pull_comp (c : LogSch.Chart B U) (f : S ⟶ T) (g : T ⟶ U) :
    c.pull (f ≫ g) = (c.pull g).pull f :=
  ext_raw (by simp) (fun _ => rfl)

lemma pre_pull (c : LogSch.Chart B T) (u : A.Hom B) (f : S ⟶ T) :
    (c.pre u).pull f = (c.pull f).pre u := rfl

lemma IsStrict.pull {c : LogSch.Chart B T} (hc : c.IsStrict)
    {f : S ⟶ T} (hf : f.IsStrict) : (c.pull f).IsStrict :=
  hc.post hf


end

universe u v

end PLRingSh.Chart

namespace LogSch

variable (K : Type) [CommRing K]

variable (B : PLRing.{0,0})

variable {B} {A C : PLRing.{0,0}}

lemma _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.iff_pull
    {D : PLRing} {c : Chart D T} (hc : c.IsStrict) (f : S ⟶ T) :
    (c.pull f).IsStrict ↔ f.IsStrict :=
  ⟨fun h x => Prelog.Hom.IsStrict.of_comp (h x) (hc _), hc.pull⟩

lemma fromSp_ext {c d : Chart (Prelog.units K).bundle S} (e : c.geom = d.geom) :
    c = d := by
  have h : c.ring = d.ring := by rw [← c.spCoord_geom, e, d.spCoord_geom]
  refine PLRingSh.Chart.ext_raw (DFunLike.congr_fun h) (fun m => funext fun x => ?_)
  apply (S.isLog x).inj
  · rw [c.map_apply]
    change IsUnit ((S.PL.stalk x).α ((c.stalk x).map m))
    rw [PLRing.Hom.comm]
    exact (Units.isUnit m).map _
  · exact congrFun ((c.comm m).trans (by rw [h, ← d.comm])) x

lemma unitsChart_isAffine : (unitsChart K).IsAffine where
  strict _x := .of_trivial _ (fun m => (Units.isUnit m).map _) (fun _ => Units.isUnit _)
  iso := (unitsChart_geom K).symm ▸ (inferInstance : IsIso (𝟙 (Sp K)))

end LogSch

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Scheme
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {S T U : LogSch}

namespace LogSch

def IsMod (S : LogSch) (p : ℕ) : Prop := (p : Γ(S.X, ⊤)) = 0

variable (p : ℕ) [Fact p.Prime]

/-- Absolute log Frobenius. -/
def frob (h : S.IsMod p) : S ⟶ S where
  hom := S.X.frobenius p h
  log := {
    stalk := fun x => {
      map := powMonoidHom p
      comm := fun m => (map_pow (S.α x) m p).trans
        (S.X.frobenius_stalkMap p h x _).symm
    }
    good := fun _ _ hg => PrelogSh.good_pow ((𝟙 S : S ⟶ S).log.good hg) p
  }

@[simp] lemma frob_hom (h : S.IsMod p) :
    (frob p h).hom = S.X.frobenius p h := rfl

@[simp] lemma frob_rawMap (h : S.IsMod p) (m : S.log.Raw) :
    (frob p h).rawMap m = m ^ p := rfl

@[reassoc] lemma frob_naturality (hs : S.IsMod p) (ht : T.IsMod p) (f : S ⟶ T) :
    f ≫ frob p ht = frob p hs ≫ f :=
  Hom.ext (Scheme.frobenius_naturality p hs ht f.hom) (fun m => map_pow f.rawMap m p)

end LogSch

def PLRing.frob (p : ℕ) [Fact p.Prime] {B : PLRing} (h : (p : B.A) = 0) : B.Hom B where
  ring := Scheme.powMapChar _ p h 1
  log := {
    map := powMonoidHom p
    comm := fun _ => (map_pow _ _ _).trans (by rw [Scheme.powMapChar_apply, pow_one])
  }

@[simp] lemma PLRing.frob_ring (p : ℕ) [Fact p.Prime] {B : PLRing}
    (h : (p : B.A) = 0) (x : B.A) :
    (frob p h).ring x = x ^ p := by
  change x ^ p ^ 1 = _
  rw [pow_one]

@[simp] lemma PLRing.frob_map (p : ℕ) [Fact p.Prime] {B : PLRing}
    (h : (p : B.A) = 0) (m : B.M) :
    (frob p h).map m = m ^ p := rfl

end OAI.NumberTheory.Transcendence

universe w u v

namespace OAI.NumberTheory.Transcendence

variable {S T : LogSch} {f : S ⟶ T}

namespace LogSch.Hom

variable {ι κ : Type*} [Finite ι] [Finite κ] {x : S.X}

lemma isCoord_free (ht : T.TrivialAt (f.hom x)) {z : ι → S.M x} {y : κ → S.X.Os x}
    (hz : (S.log.stalk x).IsFreeChart z)
    (hc : f.hom.Chart x (Sum.elim (S.α x ∘ z) y)) :
    PLRing.Hom.IsCoord.{0} (f.stalkMap x) ((S.stalk x).logTerms z y) :=
  .of_free ht hz hc.nilCoord

lemma pull_unitsChart {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (unitsChart A).pull (unitsMap (Sp.map φ)) =
      (unitsChart B).pre (Prelog.unitsMap φ).bundle :=
  fromSp_ext _ (by
    rw [PLRingSh.Chart.geom_pre, PLRingSh.Chart.geom_pull]
    rw [unitsChart_geom, unitsChart_geom, unitsMap_hom]
    exact (Category.comp_id (Sp.map φ)).trans (Category.id_comp _).symm)

end LogSch.Hom
end OAI.NumberTheory.Transcendence

open Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence

variable {S T S₀ T₀ : LogSch} {A B : PLRing.{0, 0}}

namespace PLRingSh.Chart

variable (c : LogSch.Chart A S)

/-- Ideal induced by a chart. -/
def ideal (I : Ideal A.A) : S.X.IdealSheafData :=
  (Sp.ideal I).comap c.geom

lemma stalk_ideal (I : Ideal A.A) (x : S.X) :
    (c.ideal I).stalk x = I.map (c.stalk x).ring := by
  rw [ideal, stalk_comap, Sp.stalk_ideal, Ideal.map_map]
  congr 1
  exact RingHom.ext fun a => congrFun (DFunLike.congr_fun c.spCoord_geom a) x

lemma ideal_pull (I : Ideal A.A) (f : T ⟶ S) :
    (c.pull f).ideal I = (c.ideal I).comap f.hom := by
  rw [ideal, ideal, geom_pull, comap_comp]

lemma ideal_pre (φ : B.Hom A) (J : Ideal B.A) :
    (c.pre φ).ideal J = c.ideal (J.map φ.ring) := by
  rw [ideal, ideal, geom_pre, comap_comp, Sp.comap_ideal]

lemma ideal_mono : Monotone c.ideal := fun _ _ h =>
  (le_iff_stalk ..).mpr (fun x => by rw [stalk_ideal, stalk_ideal]; exact Ideal.map_mono h)

/-- Closed reduction by an ideal coming from the chart. -/
structure IsReduction (I : Ideal A.A) (i : S₀ ⟶ S) : Prop where
  strict : i.IsStrict
  closed : IsClosedImmersion i.hom
  ker : i.hom.ker = c.ideal I

namespace IsReduction

variable {c} {i : S₀ ⟶ S} {I : Ideal A.A} (hi : c.IsReduction I i)

include hi

lemma mono : Mono i :=
  have := hi.closed
  hi.strict.mono

lemma ideal_reduced : (c.pull i).ideal I = ⊥ := by
  rw [ideal_pull, ← hi.ker, comap_eq_bot_iff]

lemma exists_lift (f : T ⟶ S) (h : (c.pull f).ideal I = ⊥) : ∃ g : T ⟶ S₀, g ≫ i = f := by
  have := hi.closed
  rw [ideal_pull, ← hi.ker, comap_eq_bot_iff] at h
  exact ⟨_, hi.strict.lift_comp f _ (IsClosedImmersion.lift_fac i.hom f.hom h)⟩

omit hi

lemma of_affine (hc : c.IsAffine) {d : LogSch.Chart B S₀} (hd : d.IsAffine)
    {φ : A.Hom B} (hs : Function.Surjective φ.ring) (hk : RingHom.ker φ.ring = I)
    (hst : φ.log.IsStrict) (e : c.pull i = d.pre φ) :
    c.IsReduction I i := by
  have := hc.iso
  have := hd.iso
  have sq : IsPullback i.hom d.geom c.geom (Sp.map φ.ring) :=
    .of_vert_isIso ⟨by rw [← geom_pull, e, geom_pre]⟩
  obtain ⟨h, h'⟩ := sq.closed_ker (.spec_of_surjective _ hs)
  refine ⟨(hc.strict.iff_pull _).mp ?_, h, ?_⟩
  · rw [e]
    exact hd.strict.pre hst
  · rw [h', Sp.ker_map, hk, ideal]

end IsReduction
end PLRingSh.Chart

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Deep.Crys

/-- An affine log PD base with specified closed reduction. -/
structure Base where
  B : PLRing.{0, 0}
  S : LogSch
  chart : LogSch.Chart B S
  affine : chart.IsAffine
  log : B.log.IsLog
  cancel : IsCancelMul B.M
  pd : MainPD B.A
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0
  S₀ : LogSch
  ι : S₀ ⟶ S
  red : chart.IsReduction pd.ideal ι

namespace Base

instance instMonoLogSchι (a : Base) : Mono a.ι := a.red.mono

/-- Morphism of such bases; includes the induced morphisms on schemes as data. -/
structure Hom (a b : Base) where
  scal : b.B.Hom a.B
  dp : b.pd.pd.IsDPMorphism a.pd.pd scal.ring
  hom : a.S ⟶ b.S
  pull : b.chart.pull hom = a.chart.pre scal
  sp : a.S₀ ⟶ b.S₀
  w : sp ≫ b.ι = a.ι ≫ hom

variable {a b c : Base}

@[ext] lemma Hom.ext {f g : Hom a b} (h : f.scal = g.scal) : f = g := by
  have : f.hom = g.hom := b.affine.hom_ext (by rw [f.pull, g.pull, h])
  have : f.sp = g.sp := (cancel_mono b.ι).mp (by rw [f.w, g.w, this])
  cases f; cases g; congr

instance instCategory : Category Base where
  Hom := Hom
  id a := {
    scal := .id _
    dp := a.pd.isDPMorphism (.id _)
    hom := 𝟙 _
    pull := a.chart.pull_id
    sp := 𝟙 _
    w := by simp
  }
  comp f g := {
    scal := f.scal.comp g.scal
    dp := f.dp.comp _ g.dp
    hom := f.hom ≫ g.hom
    pull := by rw [PLRingSh.Chart.pull_comp, g.pull, PLRingSh.Chart.pre_pull, f.pull]; rfl
    sp := f.sp ≫ g.sp
    w := by rw [Category.assoc, g.w, ←Category.assoc, f.w, Category.assoc]
  }
  id_comp f := by apply Hom.ext; exact PLRing.Hom.id_comp f.scal
  comp_id f := by apply Hom.ext; exact PLRing.Hom.comp_id f.scal
  assoc f g h := by apply Hom.ext; exact PLRing.Hom.comp_assoc f.scal g.scal h.scal

attribute [reassoc (attr := simp)] Hom.w

@[simp] lemma id_scal (a : Base) : (𝟙 a : a ⟶ a).scal = .id _ := rfl
@[simp] lemma id_hom (a : Base) : (𝟙 a : a ⟶ a).hom = 𝟙 _ := rfl
@[simp] lemma id_sp (a : Base) : (𝟙 a : a ⟶ a).sp = 𝟙 _ := rfl

@[simp] lemma comp_scal (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).scal = f.scal.comp g.scal := rfl
@[simp] lemma comp_hom (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[simp] lemma comp_sp (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).sp = f.sp ≫ g.sp := rfl

section

variable (φ : b.B.Hom a.B) (dp : b.pd.pd.IsDPMorphism a.pd.pd φ.ring)

def homMk (f : a.S ⟶ b.S) (e : b.chart.pull f = a.chart.pre φ)
    (dp : b.pd.pd.IsDPMorphism a.pd.pd φ.ring) : a ⟶ b :=
  have h := b.red.exists_lift (a.ι ≫ f) (by
    rw [PLRingSh.Chart.pull_comp, e, PLRingSh.Chart.pre_pull, PLRingSh.Chart.ideal_pre]
    exact bot_unique ((PLRingSh.Chart.ideal_mono _ dp.ideal_comp).trans
      (le_of_eq a.red.ideal_reduced)))
  ⟨φ, dp, f, e, h.choose, h.choose_spec⟩

@[simp] lemma homMk_scal (f : a.S ⟶ b.S) (e) : (homMk φ f e dp).scal = φ := rfl
@[simp] lemma homMk_hom (f : a.S ⟶ b.S) (e) : (homMk φ f e dp).hom = f := rfl

def ofScal : a ⟶ b := homMk φ _ (b.affine.pull_lift (a.chart.pre φ)) dp

@[simp] lemma ofScal_scal : (ofScal φ dp).scal = φ := rfl

end

@[implicit_reducible]
def standard (B : PLRing.{0, 0}) (hl : B.log.IsLog) (hc : IsCancelMul B.M) (P : MainPD B.A)
    (hn : IsNilpotent P.π) (hs : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0) : Base where
  B := B
  S := LogSch.affine B
  chart := LogSch.affineChart B
  affine := LogSch.affineChart_isAffine B
  log := hl
  cancel := hc
  pd := P
  nil := hn
  safe := hs
  S₀ := LogSch.affine (B.log.push (Ideal.Quotient.mk P.ideal)).bundle
  ι := LogSch.affineMap (B.log.pushHom (Ideal.Quotient.mk P.ideal)).bundle
  red := .of_affine (LogSch.affineChart_isAffine B) (LogSch.affineChart_isAffine _)
    (φ := (B.log.pushHom (Ideal.Quotient.mk P.ideal)).bundle)
    Ideal.Quotient.mk_surjective Ideal.mk_ker (Prelog.pushHom_strict ..)
    (LogSch.pull_affineMap _)

end Base

/-- Base data for ordinary de Rham, including a choice of the quotient map. -/
structure Data (R k : Type) [CommRing R] [CommRing k] where
  pd : MainPD R
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : R) = 0
  red : R →+* k
  surj : Function.Surjective red
  ker : RingHom.ker red = pd.ideal

namespace Data

open LogSch

variable {R R' k k' : Type} [CommRing R] [CommRing R'] [CommRing k] [CommRing k']
    (a : Data R k) (b : Data R' k')

@[implicit_reducible]
def base : Base where
  B := (Prelog.units R).bundle
  S := units (Sp R)
  chart := unitsChart R
  affine := unitsChart_isAffine R
  log := Prelog.units_isLog R
  cancel := inferInstanceAs (IsCancelMul Rˣ)
  pd := a.pd
  nil := a.nil
  safe := a.safe
  S₀ := units (Sp k)
  ι := unitsMap (Sp.map a.red)
  red := .of_affine (unitsChart_isAffine R) (unitsChart_isAffine k)
    (φ := (Prelog.unitsMap a.red).bundle)
    a.surj a.ker (Prelog.unitsMap_strict _) (Hom.pull_unitsChart _)

def map (φ : R →+* R') (dp : a.pd.pd.IsDPMorphism b.pd.pd φ)
    (ψ : k →+* k') (e : ψ.comp a.red = b.red.comp φ) :
    b.base ⟶ a.base where
  scal := (Prelog.unitsMap φ).bundle
  dp := dp
  hom := unitsMap (Sp.map φ)
  pull := Hom.pull_unitsChart _
  sp := unitsMap (Sp.map ψ)
  w := by
    change _ ≫ unitsMap _ = unitsMap _ ≫ _
    rw [← unitsMap_comp, ← unitsMap_comp, ← Sp.map_comp, e, Sp.map_comp]

section

variable (φ : R →+* R') (dp : a.pd.pd.IsDPMorphism b.pd.pd φ)
    (ψ : k →+* k') (e : ψ.comp a.red = b.red.comp φ)

@[simp] lemma map_scal : (a.map b φ dp ψ e).scal = (Prelog.unitsMap φ).bundle := rfl
@[simp] lemma map_hom : (a.map b φ dp ψ e).hom = unitsMap (Sp.map φ) := rfl
@[simp] lemma map_sp : (a.map b φ dp ψ e).sp = unitsMap (Sp.map ψ) := rfl

end

end Data

end OAI.NumberTheory.Transcendence.Deep.Crys
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_TraySh_PLDiagram
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagram coefficients in pre-log rings

`PLRingCoeffs`: a sheaf of pre-log rings over each component of the sites
diagram, contravariant. `Map` over a fixed geometric base (same index diagram).
`Hom` for identity base. Composition laws phrased via `Arrow` (total arrows).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.comp Geom.id

namespace PLRingSh

variable {S : Site} {T : Site} {U : Site} {V : Site}

variable {f f' : Geom T S} {g : Geom U T}
variable {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U} {D : PLRingSh V}
variable {A' : PLRingSh S} {B' : PLRingSh T}


abbrev Arrow.raw (u : A.Arrow B) := u.toMap.raw

lemma Arrow.raw_ext {u v : A.Arrow B} (e : u.base = v.base) (h : u.raw = v.raw) : u = v := by
  cases u; cases v; cases e; cases Map.ext h; rfl

end PLRingSh

universe u v w

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_TraySh_PLDiagramGeom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.ofScal_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.frob_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord.basis_apply _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.term_shift _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.comp_term _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.dTerm_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.id_term _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inl _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.PLRing.frob_map _root_.OAI.NumberTheory.Transcendence.PLRing.frob_ring _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prelog coefficients from diagrams

`LogSch.pls` and `LogFam.pls`: diagrams of PLRing sheaves.
Compatible charts. A diagram of families over a charted base
is itself compatibly charted.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

namespace LogSch

lemma comp_pl {S T U : LogSch} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).pl.arrow = f.pl.arrow.comp g.pl.arrow := by
  refine PLRingSh.Arrow.raw_ext (comp_geom f g) (PLRing.Hom.ext ?_ rfl)
  change (f.hom ≫ g.hom).rawMap = f.hom.rawMap.comp g.hom.rawMap
  ext1
  simp

open Functor

end LogSch

/-! ## Compatible charts -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_TraySh_PLExtra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further sheaf-of-pre-log-rings API

* Godement comonad, coalgebras
* descent along surjective maps
* stalkwise isomorphisms
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {f : Geom T S}

open Function
open Site (G)

namespace Site.G

@[implicit_reducible]
def pl (P : S.pt → PLRing) (p : S.pt) : PLRing :=
  (prelog (fun q => (P q).log) p).bundle

end Site.G

namespace PLRingSh

section
variable {P : S.pt → PLRing}

@[implicit_reducible]
def ofCoactEq (a : Sheets (fun q => (P q).A)) (m : Sheets (fun q => (P q).M))
    (u : ∀ q, (P q).Hom (G.pl P q))
    (h : a.coact = fun q x => (u q).ring x) (k : m.coact = fun q x => (u q).map x) :
    PLRingSh S := by
  have : a.Additive :=
    a.additive_of_coact_add (by rw [h]; exact fun q => map_add (u q).ring)
  have : a.HasMul := {
    one := by rw [Sheets.global_iff_coact, h]; exact fun q => map_one (u q).ring
    mul := by rw [Sheets.map₂_iff_coact, h]; exact fun q => map_mul (u q).ring
  }
  exact {
    A := {
      stalk q := (P q).A
      sheets := a
      good_zero := a.good_zero _
      good_one := a.good_one _
      good_add := Sheets.Good.add
      good_neg := Sheets.Good.neg
      good_mul := Sheets.Good.mul
    }
    log := {
      stalk q := (P q).log
      sheets := m
      hasMul := {
        one := by rw [Sheets.global_iff_coact, k]; exact fun q => map_one (u q).map
        mul := by rw [Sheets.map₂_iff_coact, k]; exact fun q => map_mul (u q).map
      }
      good := by
        change m.Map a _
        rw [Sheets.map_iff_coact, h, k]
        exact fun q x => ((u q).comm x).symm
    }
  }

end

end PLRingSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_DiffSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presentations for sheaves of differential forms

`DiffSh P` places a `Diff` (a type of differential forms) at each stalk
with openness of relation predicates. Compatibility of maps (`Allows`)
is checked stalkwise.

For the resulting sheaf of de Rham complexes see `FormsSh`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {A : RingSh X}

namespace DiffSh

variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

/-! ## Basic presentations -/

lemma rel_stalk (p : Y.pt) : (rel φ).stalk p = Diff.rel (φ.stalk p) := rfl

variable {K : Type*} [CommRing K]

/-! ## Constants and relative maps -/

def IsConst (D : DiffSh P) (s : A.Raw) : Prop := ∀ p, (D.stalk p).dx (s p) = 0

def IsLogConst (D : DiffSh P) (s : P.Raw) : Prop := ∀ p, (D.stalk p).dlog (s p) = 0

lemma rel_const (φ : P.Map Q a) (s : A.Raw) : (rel φ).IsConst (a.rawMap s) :=
  fun p => Diff.rel_dx (φ.stalk p) (s (f p))

lemma rel_logConst (φ : P.Map Q a) (s : P.Raw) : (rel φ).IsLogConst (φ.rawMap s) :=
  fun p => Diff.rel_dlog (φ.stalk p) (s (f p))

lemma allows_rel (dx : ∀ s, F.IsConst (b.rawMap (a.rawMap s)))
    (dlog : ∀ s, F.IsLogConst (ψ.rawMap (φ.rawMap s))) :
    (rel φ).Allows F ψ := by
  classical
  intro p
  rw [rel_stalk]
  apply Diff.allows_rel
  · intro x
    have t := dx (Function.update 0 (f (g p)) x) p
    rwa [RingSh.Map.rawMap_apply, RingSh.Map.rawMap_apply, Function.update_self] at t
  · intro x
    have t := dlog (Function.update 1 (f (g p)) x) p
    rwa [PrelogSh.Map.rawMap_apply, PrelogSh.Map.rawMap_apply, Function.update_self] at t

end DiffSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Divisors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineHom_hom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_id _root_.OAI.NumberTheory.Transcendence.LogSch.frob_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineHom _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord.basis_apply _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.PLRing.frob_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsAffine.lift_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsAffine.pull_lift _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log structure from labels

`OAI.NumberTheory.Transcendence.LogSch.ofDivisors D` has as monoid the functions locally generating
monomials in the labelled ideals `D`. No hypotheses on the ideals needed for the
definitions/maps here; later mostly used with SNC divisors, then with better chart results.
In particular, unlike the full divisorial log structure, this has the intended monoid
even in families over non-normal bases.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.LogSch

open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{0}} {ι κ : Type*} (D : ι → X.IdealSheafData) {x : X}

/-- Log scheme of functions generating monomials in the labelled ideals. -/
@[implicit_reducible]
def ofDivisors : LogSch where
  X := X
  log := .submonoid _ (divisorsSub_open D)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorsSub_of_isUnit D u.isUnit)

lemma ofDivisors_injective : (ofDivisors D).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorsSub_open D)

lemma ofDivisors_monomial (a : (ofDivisors D).M x) :
    ∃ I ∈ monomials D, I.stalk x = Ideal.span {(ofDivisors D).α x a} := by
  obtain ⟨a, I, hI, s, -, rfl, he⟩ := a
  exact ⟨I, hI, he.self_of_nhds⟩

lemma trivialAt_ofDivisors (h : ∀ i, x ∉ (D i).support) : (ofDivisors D).TrivialAt x := by
  intro a
  obtain ⟨I, hI, e⟩ := ofDivisors_monomial D a
  rw [← Ideal.span_singleton_eq_top, ← e]
  clear e
  induction hI using Submonoid.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    simpa [mem_support_iff_stalk_ne_top] using h i
  | one => simp
  | mul _ _ _ _ h₁ h₂ => simp [h₁, h₂]

/-- Log element defined by a stalk generator of a label of finite type. -/
def ofGenerator (i : ι) (h : (D i).FG)
    (a : X.Os x) (e : (D i).stalk x = Ideal.span {a}) : (ofDivisors D).M x :=
  ⟨a, mem_divisorsSub_of_fg D (mem_monomials D i) h e⟩

@[simp]
lemma α_ofGenerator (i : ι) (h : (D i).FG) (a : X.Os x) (e) :
    (ofDivisors D).α x (ofGenerator D i h a e) = a := rfl

variable {D} {E : κ → Y.IdealSheafData}

/-- Log scheme morphism, requiring the pullbacks to be globally monomial. -/
def ofDivisorsMap (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f ∈ monomials D) : ofDivisors D ⟶ ofDivisors E where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x a => ⟨f.mapOs x ((ofDivisors E).α (f x) a), by
      obtain ⟨a, I, hI, s, hs, rfl, e⟩ := a
      refine ⟨I.comap f, ?_, _, hs.map f x, rfl, ?_⟩
      · clear e
        induction hI using Submonoid.closure_induction with
        | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact h i
        | one =>
          change Scheme.IdealSheafData.comap ⊤ f ∈ _
          rw [Scheme.IdealSheafData.comap_top]
          exact one_mem _
        | mul _ _ _ _ h₁ h₂ =>
          rw [comap_mul]
          exact mul_mem h₁ h₂
      · filter_upwards [(f.continuous.tendsto x).eventually e] with y ey
        rw [stalk_comap, ey, Ideal.map_span, Set.image_singleton]
        rfl⟩)
    (fun _ _ => rfl) (ofDivisors_injective D)

@[simp] lemma ofDivisorsMap_hom (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f ∈ monomials D) : (ofDivisorsMap f h).hom = f := rfl

/-- In particular, a morphism matching labels. -/
def ofDivisorsMatch {E : ι → Y.IdealSheafData} (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f = D i) : ofDivisors D ⟶ ofDivisors E :=
  ofDivisorsMap f fun i => by rw [h]; exact mem_monomials D i

@[simp] lemma ofDivisorsMatch_hom {E : ι → Y.IdealSheafData} (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f = D i) : (ofDivisorsMatch f h).hom = f := rfl

section One

/-- Singleton version. -/
abbrev ofOne (I : X.IdealSheafData) := ofDivisors (fun _ : Unit => I)

variable {I : X.IdealSheafData} {J : Y.IdealSheafData}

lemma trivialAt_ofOne (hx : x ∉ I.support) : (ofOne I).TrivialAt x :=
  trivialAt_ofDivisors _ (fun _ => hx)

def ofOneMatch (f : X ⟶ Y) (h : J.comap f = I) : ofOne I ⟶ ofOne J :=
  ofDivisorsMatch f (fun _ => h)

@[simp] lemma ofOneMatch_hom (f : X ⟶ Y) (h : J.comap f = I) :
    (ofOneMatch f h).hom = f := rfl

def ofOneOrd (f : X ⟶ Y) (h : ∀ x, f x ∉ J.support) : units X ⟶ ofOne J :=
  fromUnits _ f fun x => trivialAt_ofOne (h x)

@[simp] lemma ofOneOrd_hom (f : X ⟶ Y) (h : ∀ x, f x ∉ J.support) :
    (ofOneOrd f h).hom = f := rfl

end One

end OAI.NumberTheory.Transcendence.LogSch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_DivisorSpec
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Divisorial log structures are generated by boundary equations -/

section

namespace OAI.NumberTheory.Transcendence.LogSch

open CategoryTheory AlgebraicGeometry

class DivisorFacts : Prop where
  equal {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Sp K} {ι : Type}
    {D : ι → X.IdealSheafData} (h : f.SNC D) :
    (divisorial X {x | ∀ i, x ∉ (D i).support}).log = (ofDivisors D).log

end OAI.NumberTheory.Transcendence.LogSch
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_DivisorProof
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison with divisorial log structure

For SNC over fields, the label-generated log structure is the full
divisorial one. Locally, a germ invertible off the boundary divides a
power of the product of boundary equations. The latter are prime up to
discarding unit labels, so this suffices.
-/

section

namespace OAI.NumberTheory.Transcendence.LogSch

open CategoryTheory AlgebraicGeometry Filter Topology
open Scheme Scheme.Hom IdealSheafData

variable {X : Scheme.{0}} {x : X} {ι : Type} {D : ι → X.IdealSheafData}

lemma divides [Fintype ι] {a : X.Os x} (ha : a ∈ divisorialSub X (off D) x)
    (z : ι → X.Os x) (hz : ∀ i, (D i).stalk x = Ideal.span {z i}) :
    ∃ n : ℕ, a ∣ (∏ i, z i) ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff]
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP,h⟩
  by_contra hb
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  let y := (X.ptOs x).map (algebraMap _ P.ResidueField)
  have hgen : y.support ⤳ x :=
    ((X.ptOs x).specializes_support_map _).trans (by rw [pt.support_ptOs])
  have hy : y.support ∈ off D := by
    intro i
    have hi : z i ∉ P := fun hm => hb (P.mem_of_dvd
      (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hm)
    rw [← eval_ne_top_iff, not_ne_iff]
    dsimp only [y]
    rw [eval_map,eval_ptOs,hz,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_eq_top]
    exact Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.mp hi)
  have e := (mem_divisorialSub _ _ hs).mp ha
  have hu : IsUnit (s y.support) := (e.filter_mono hgen).self_of_nhds hy
  have : IsUnit (y.eval s) := hu.map y.evalOs
  dsimp only [y] at this
  rw [pt.eval_map_of_reg, pt.eval_ptOs] at this
  · exact this.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr (hP (Ideal.subset_span rfl)))
  · rwa [pt.support_ptOs]

variable {K : Type} [Field K] {f : X ⟶ Sp K}

lemma label_prime (h : f.SNC D) (i : ι) (hx : x ∈ (D i).support) :
    ((D i).stalk x).IsPrime := by
  obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
  have := (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1
  have := ((D i).subschemeι ≫ f).isDomain_os y
  have e := (D i).subschemeι.stalk_ker y
  rw [ker_subschemeι] at e
  rw [e]
  exact RingHom.ker_isPrime _

lemma compare_sub (h : f.SNC D) (x : X) :
    divisorialSub X (off D) x = divisorsSub D x := by
  apply le_antisymm
  · intro a ha
    have := h.smooth
    have := f.isDomain_os x
    have := h.finite
    let := Fintype.ofFinite ι
    choose z hn hz using (h.sncAt x).principal
    obtain ⟨n,hb⟩ := divides ha z hz
    refine factor_mem (z := z) ?_ ?_ (fun _ => mem_divisorsSub_of_isUnit D) ?_ hb
    · intro i
      by_cases hx : x ∈ (D i).support
      · right
        rw [← Ideal.span_singleton_prime (nonZeroDivisors.ne_zero (hn i)), ← hz]
        exact label_prime h i hx
      · left
        simpa [mem_support_iff_stalk_ne_top,hz,Ideal.span_singleton_eq_top] using hx
    · exact fun i => mem_divisorsSub_of_fg D (mem_monomials D i) (h.fg i) (hz i)
    · exact pow_mem (prod_mem (fun i _ => Submonoid.subset_closure (Set.mem_range_self (f := z) i))) _
  · rintro _ ⟨I,hI,s,hs,rfl,e⟩
    rw [mem_divisorialSub X _ hs]
    filter_upwards [hs.eventually,e.eventually_nhds] with y hy ey
    intro ho
    exact trivialAt_ofDivisors D ho ⟨s y,I,hI,s,hy,rfl,ey⟩

theorem DivisorFacts.assemblyStep : DivisorFacts where
  equal h := by
    dsimp only [divisorial,ofDivisors]
    congr 1
    exact funext (compare_sub h)

end OAI.NumberTheory.Transcendence.LogSch
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_SNCDivisors
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.comp_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.id_sp _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineHom_hom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_id _root_.OAI.NumberTheory.Transcendence.LogSch.frob_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineHom _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsCoord.basis_apply _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.PLRing.frob_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsAffine.lift_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsAffine.pull_lift _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free charts for relative SNC

The log structure made from labelled ideals has free charts given by generators of all the
labels (or just the active ones). Also, label-matching maps are strict.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LogSch

open Scheme.IdealSheafData Scheme.Hom Prelog

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X}
variable {ι κ : Type*} {D : ι → X.IdealSheafData}

local notation "L" => ofDivisors D

lemma ofDivisors_unit_mul {a b : (ofDivisors D).M x}
    (e : Ideal.span {(L).α x a} = Ideal.span {(L).α x b}) :
    ∃ u, a = ((L).isLog x).unit u * b := by
  obtain ⟨u, hu⟩ := associated_of_span_local (R := X.Os x) e.symm
  refine ⟨u, ofDivisors_injective D x ?_⟩
  rw [mul_comm, map_mul, IsLog.α_unit]
  exact hu.symm

lemma free_active (h : f.SNCAt x D) (z : active x D → (L).M x)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {(L).α x (z i)}) :
    ((L).log.stalk x).IsFreeChart z := by
  apply IsFreeChart.of_bijective ((L).isLog x)
  constructor
  · classical
    have := h.finite
    let := Fintype.ofFinite (active x D)
    rintro ⟨n, u⟩ ⟨m, v⟩ e
    dsimp only at e
    have ee := congrArg ((L).α x) e
    simp only [FreeM.lift_fintype, map_mul, map_prod, map_pow, IsLog.α_unit] at ee
    have ed : Associated (∏ i, (L).α x (z i) ^ n.toAdd i)
        (∏ i, (L).α x (z i) ^ m.toAdd i) := by
      refine ⟨u * v⁻¹, ?_⟩
      rw [Units.val_mul, ← mul_assoc, ee]
      simp
    have hr := h.restrict (Subtype.val_injective (p := fun i => x ∈ (D i).support))
    have en : n = m := by
      apply Multiplicative.toAdd.injective
      ext i
      exact le_antisymm
        ((hr.monomial_dvd hz _ _).mp ed.dvd i i.2)
        ((hr.monomial_dvd hz _ _).mp ed.dvd' i i.2)
    subst m
    exact Prod.ext rfl (Units.ext ((mul_cancel_left_mem_nonZeroDivisors
      (prod_mem fun i _ => pow_mem (hr.generator_regular i (hz i)) _)).mp ee))
  · intro a
    obtain ⟨I, hI, e⟩ := ofDivisors_monomial D a
    obtain ⟨n, en⟩ : ∃ n, I.stalk x = Ideal.span {(L).α x (FreeM.lift z n)} := by
      clear e
      induction hI using Submonoid.closure_induction with
      | mem _ hi =>
        obtain ⟨i, rfl⟩ := hi
        by_cases hi : x ∈ (D i).support
        · exact ⟨FreeM.gen ⟨i, hi⟩, by rw [FreeM.lift_gen]; exact hz ⟨i, hi⟩⟩
        · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hi
          exact ⟨1, by simp [hi]⟩
      | one => exact ⟨1, by simp⟩
      | mul _ _ _ _ h₁ h₂ =>
        obtain ⟨n, hn⟩ := h₁
        obtain ⟨m, hm⟩ := h₂
        exact ⟨n*m, by rw [stalk_mul, hn, hm, Ideal.span_singleton_mul_span_singleton,
          map_mul, map_mul]⟩
    obtain ⟨u, eu⟩ := ofDivisors_unit_mul (e.symm.trans en)
    exact ⟨(n, u), (mul_comm _ _).trans eu.symm⟩

lemma free_ofDivisors (h : f.SNCAt x D) {r : κ → ι} (hr : Function.Injective r)
    (ha : ∀ i, x ∈ (D i).support → i ∈ Set.range r)
    (z : κ → (L).M x)
    (hz : ∀ j, (D (r j)).stalk x = Ideal.span {(L).α x (z j)}) :
    ((L).log.stalk x).IsFreeChart z := by
  choose e he using fun i : active x D => ha _ i.2
  rw [← IsFreeChart.restrict e]
  · apply free_active h
    intro i
    simpa only [Function.comp_apply, he] using hz (e i)
  · intro i j hij
    exact Subtype.ext (by rw [← he, hij, he])
  · intro j hj
    rw [← Ideal.span_singleton_eq_top, ← hz, ← not_ne_iff, ← mem_support_iff_stalk_ne_top]
    exact fun h => hj ⟨⟨r j, h⟩, hr (he ⟨r j, h⟩)⟩

lemma free_all (h : f.SNCAt x D) (z : ι → (L).M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {(L).α x (z i)}) :
    ((L).log.stalk x).IsFreeChart z :=
  free_ofDivisors h Function.injective_id (fun i _ => ⟨i,rfl⟩) z hz


open Filter Topology

end OAI.NumberTheory.Transcendence.LogSch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Wedge
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wedge products and bases -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open GA Module

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P) {n : ℕ}

@[expose] def wedge (n : ℕ) : D.Omega [⋀^Fin n]→ₗ[A] D.cdga.Piece n :=
  (Exterior.power A _ n).toLinearMap.compAlternatingMap (exteriorPower.ιMulti A n)

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_BC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The base-change predicate for ringed site modules

A semilinear map exhibits pullback iff it does so on each point.
Here we use this pointwise condition to define `ModSh.Map.IsBC` and
deduce the universal property (`lift`, `liftMap`).

Whenever possible, it's helpful to use this predicate rather than
actual pullbacks. E.g. to base change a map, see `IsBC.baseChange`
or `IsBC.baseChangeMap`; to compare two models, see `IsBC.liftEquiv`.

See also `ModSh.Pull` for existence of pullbacks, `ModSh.Push` for
pushforwards.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
  {M : ModSh R} {M' : ModSh R}
  {N : ModSh S} {N' : ModSh S}
  {P : ModSh T}
  {f : Geom X Y} {g : Geom Y Z}
  {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {u : Map φ N M} {v : Map ψ P N}

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.Map.isBC_toMod (φ : RingSh.Map f S R) :
    φ.toMod.IsBC :=
  fun p ↦ OAI.NumberTheory.Transcendence.IsBC.ringHom (φ p)

namespace IsBC

lemma lift_rawMap (hu : u.IsBC) (w : Map φ N M') (s : N.Raw) :
    (hu.lift w).rawMap (u.rawMap s) = w.rawMap s :=
  funext fun p ↦ hu.lift_apply w p _

lemma postcomp_lift (hu : u.IsBC) (w : Map φ N M') :
    u.postcomp (hu.lift w) = w :=
  Map.ext_raw (hu.lift_rawMap w)

lemma iff_lift_bijective (hu : u.IsBC) (w : Map φ N M') :
    w.IsBC ↔ ∀ p, Bijective (hu.lift w p) :=
  forall_congr' fun p ↦ (hu p).iff_lift_bijective _

def homEquiv (hu : u.IsBC) (M' : ModSh R) : M.Hom M' ≃ Map φ N M' where
  toFun := u.postcomp
  invFun := hu.lift
  left_inv w := hu.ext_hom (hu.lift_apply (u.postcomp w))
  right_inv := hu.postcomp_lift

end IsBC

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback modules

We show existence of `IsBC` maps using the coaction construction.
In fact there is a module sheaf structure on *any* family of
base-changed modules. We get in particular `φ.pullMod N`, with
`φ.unitMod N` the `IsBC` map.

This also gives the converse universal property result: a universal
map is `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Site

universe u v w

namespace RingSh.Map

variable {X : Site} {Y : Site}
  {R : RingSh X} {S : RingSh Y}
  {f : Geom X Y}

variable (φ : Map f S R)

variable {N : ModSh S} {N' : ModSh S}

lemma pullHom_unitMod (u : N.Hom N') (p : X.pt) (x : N (f p)) :
    φ.pullHom u p (φ.unitMod N p x) = φ.unitMod N' p (u (f p) x) :=
  (φ.isBC_unitMod N).baseChange_apply _ _ p x

end RingSh.Map

namespace ModSh.Map

variable {X : Site} {Y : Site} {R : RingSh X} {S : RingSh Y}
  {M : ModSh R} {N : ModSh S} {f : Geom X Y}
  {φ : RingSh.Map f S R}
  (u : Map φ N M)

def fromPull : (φ.pullMod N).Hom M :=
  (φ.isBC_unitMod N).lift u

lemma fromPull_unitMod (p : X.pt) (x : N (f p)) :
    u.fromPull p (φ.unitMod N p x) = u p x :=
  (φ.isBC_unitMod N).lift_apply u p x

lemma isBC_iff_bijective_fromPull :
    u.IsBC ↔ ∀ p, Bijective (u.fromPull p) :=
  (φ.isBC_unitMod N).iff_lift_bijective u

end ModSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LineBC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundle pullback is base change of modules
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {f : C(X, Y)} (φ : RingSh.Map (TopSite.map f) S R)

theorem RingSh.Map.isBC_mapLine (L : LineBundle S) :
    (φ.mapLine L).IsBC := φ.isBC_toMod

namespace RingSh.Map

variable {L : LineBundle S} {L' : LineBundle R}

@[expose] def mapLineOfEq (h : φ.lineMap L = L') :
    ModSh.Map φ L.toMod L'.toMod where
  stalk := (φ.mapLine L).stalk
  good := by subst h; exact (φ.mapLine L).good

@[simp] theorem mapLineOfEq_stalk_apply (h : φ.lineMap L = L') (x : X) (a : S (f x)) :
    φ.mapLineOfEq h x a = φ x a := rfl

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

section pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}
variable {u : Map φ N M}

lemma isPullOn (u : Map φ N M) {W : Set X}
    (hu : ∀ x ∈ W, OAI.NumberTheory.Transcendence.IsBC (φ x) (u x)) :
    N.IsPullOn M W f (fun x => φ x) (fun x => u x) where
  continuousAt _ _ := f.continuous.continuousAt
  map_zero _ := map_zero _
  regAt_ring _ _ hs := φ.regAt hs
  regAt _ _ hs := u.regAt hs
  bc x hx := ⟨φ x, rfl, hu x hx⟩

namespace IsBC

lemma isPullOn (h : u.IsBC) :
    N.IsPullOn M Set.univ f (fun x => φ x) (fun x => u x) :=
  u.isPullOn fun _ _ => h _

end IsBC

end pull

end Map

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Clean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clean coordinate flags

Apply the tangent criterion and coordinate exchange to build
coordinates compatible with any clean flag.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C : Ideal P.A} {c d : ℕ}
  {ι κ : Type} {z : ι → P.A}

namespace Place

open AlgebraicGeometry.Scheme

lemma Coord.card_le (h : P.Coord z) : Nat.card ι ≤ P.dim := Hom.Coord.card_le h

lemma Coord.exists_chart (h : P.Coord z) :
    ∃ t : Fin (P.dim - Nat.card ι) → P.A, P.Chart (Sum.elim z t) :=
  Hom.Coord.exists_chart h

open IsLocalRing in
lemma Coord.append_of_diff (h : P.Coord z) {t : P.A}
    (δ : P.Diff) (hδ : ∀ i, δ (z i) ∈ P.m) (u : IsUnit (δ t)) :
    P.Coord (Sum.elim z (fun _ : Unit => t)) := by
  rw [coord_iff, RingHom.formalCoord_iff_surjective_evalPi
    P.formallySmooth P.eft (residue P.A)]
  let d : P.scalar.Tangent (residue P.A) := RingHom.Tangent.map (residue P.A) δ
  have hz (i) : d (z i) = 0 := (residue_eq_zero_iff _).mpr (hδ i)
  have ht : d t ≠ 0 := (u.map (residue P.A)).ne_zero
  intro f
  obtain ⟨e, he⟩ := (coord_iff.mp h).surjective_evalPi (residue P.A) (f ∘ Sum.inl)
  refine ⟨e + ((f (.inr ()) - e t) / d t) • d, funext ?_⟩
  rintro (i|⟨⟩)
  · simp only [RingHom.Tangent.evalPi_apply, RingHom.Tangent.add_apply,
      RingHom.Tangent.smul_apply, Sum.elim_inl, hz, mul_zero, add_zero]
    exact congrFun he i
  · simp [div_mul_cancel₀ _ ht]

end Place

lemma Clean.le_dim (h : Clean H c) (ne : H ≠ ⊤) : c ≤ P.dim := by
  obtain ⟨z, hz, _⟩ := h ne
  simpa only [Nat.card_fin] using hz.card_le

lemma Clean.section_of_diff (h : Clean H c) {t : P.A}
    (δ : P.Diff) (hδ : Logs δ H) (u : IsUnit (δ t)) :
    Clean (H ⊔ van t) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
    (hz.append_of_diff δ (fun i => le_m he (hδ (mem_gen _ _))) u).clean

lemma Clean.coord [Finite ι] (h : Clean H c) (ne : H ≠ ⊤)
    (eq : gen z = H) (card : Nat.card ι = c) :
    P.Coord z := by
  obtain ⟨w, hw, rfl⟩ := h ne
  exact AlgebraicGeometry.Scheme.Hom.Coord.of_same_span hw ne eq (by rw [card, Nat.card_fin])

lemma Clean.extend [Finite ι] (h : Clean C c) (ne : C ≠ ⊤)
    (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen w = C ∧ P.Coord (Sum.elim z w) := by
  obtain ⟨κ, _, w, card, eq⟩ := h.extend_gen ne hz le
  exact ⟨κ, inferInstance, w, card, eq, h.coord ne ((gen_elim ..).trans eq) (by
    rw [Nat.card_sum, card])⟩

lemma Clean.diff_section (h : Clean H c) {t : P.A}
    (ht : Clean (H ⊔ van t) (c+1)) (ne : H ⊔ van t ≠ ⊤) :
    ∃ δ : P.Diff, Logs δ H ∧ δ t = 1 := by
  obtain ⟨z, _, rfl⟩ := h (proper_of_le le_sup_left ne)
  have hco : P.Coord (Sum.elim z (fun _ : Unit => t)) :=
    ht.coord ne (by rw [gen_elim, gen_const]) (by rw [Nat.card_sum, Nat.card_fin, Nat.card_unique])
  obtain ⟨δ, hd⟩ := hco.diff (Sum.elim 0 1)
  refine ⟨δ, logs_gen fun i => ?_, hd (.inr ())⟩
  rw [show δ (z i) = 0 from hd (.inl i)]
  exact Ideal.zero_mem _

open IsLocalRing in
lemma Place.neat_m (P : Place k) : Neat P.m := by
  have h : ((residue P.A).comp P.scalar).FormallySmooth := by
    let := ((residue P.A).comp P.scalar).toAlgebra
    have : Algebra.EssFiniteType k (ResidueField P.A) :=
      P.eft.comp (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨z, hz, e⟩ := h.exists_formalCoord_ker P.formallySmooth P.eft
    residue_surjective (IsNoetherian.noetherian _)
  have eq : P.m = gen z := ker_residue.symm.trans e
  rw [eq]
  exact (Place.coord_iff.mpr hz).clean.neat

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order in a clean flag

On a smooth subspace, consider order along a smaller smooth center.
We work in the ambient ring, representing the subspace by
its ideal `H` and the center by `C`. Here we define the filtration,
prove differential detection by the elementary Euler identity, and
prepare to show that order is additive.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}

lemma Neat.flag_m (h : Neat H) (ne : H ≠ ⊤) : Flag H P.m :=
  ⟨h, P.neat_m, le_m ne⟩

lemma Flag.coords (h : Flag H C) (ne : C ≠ ⊤) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (z : ι → P.A) (v : κ → P.A),
      gen z = H ∧ H ⊔ gen v = C ∧ P.Coord (Sum.elim z v) := by
  obtain ⟨⟨_, hh⟩, ⟨_, hc⟩, le⟩ := h
  obtain ⟨z, hz, rfl⟩ := hh (proper_of_le le ne)
  obtain ⟨κ, _, v, _, he, he'⟩ := hc.extend ne hz le
  exact ⟨_,_,inferInstance,inferInstance,z,v,rfl,he,he'⟩

/-! ## Euler's identity -/

/-- Differential detection of symbols, using the Euler field. -/
lemma Flag.detect (h : Flag H C) (ha : Sharp H C (n+1) a) :
    ∃ δ : P.Diff, Logs δ H ∧ Sharp H C n (δ a) := by
  classical
  by_contra! bad
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords ha.proper
  let := Fintype.ofFinite κ
  choose d hd using fun i : κ => hv.diff (Sum.elim 0 (fun j => if i = j then 1 else 0))
  have dl (i) : Logs (d i) (gen z) :=
    logs_gen fun j => by rw [show (d i) (z j) = 0 from hd i (.inl j)]; exact Ideal.zero_mem _
  have vc (i) : v i ∈ C := he ▸ Submodule.mem_sup_right (mem_gen v i)
  let E : P.Diff := ∑ i, v i • d i
  have eq (x) : E x = ∑ i, v i * d i x := by simp [E]
  have ea : E a ∈ fil (gen z) C (n+1+1) := by
    rw [eq]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    refine mul_mem_fil ?_ (by rw [h.fil_one]; exact vc i)
    by_contra hn
    exact bad _ (dl i) ⟨(dl i).fil ha.mem, hn⟩
  apply ha.notMem
  apply (Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero n))).mp
  suffices E a - ((n+1 : ℕ) : P.A) * a ∈ fil (gen z) C (n+1+1) by
    simpa using Ideal.sub_mem _ ea this
  refine euler he E ?_ ?_ ?_ ha.mem
  · intro x hx; rw [eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (dl i hx)
  · intro x; rw [eq]
    exact C.sum_mem fun i _ => C.mul_mem_right _ (vc i)
  · intro j
    have this (i) : d i (v j) = if i = j then 1 else 0 := hd i (.inr j)
    simp [eq, this]

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

lemma scalar_mul (h : Flag H C) (hc : C.IsPrime)
    (ha : a ∉ C) (hb : Sharp H C n b) :
    Sharp H C n (a*b) := by
  induction n generalizing b with
  | zero =>
    rw [sharp_zero_iff h.le] at *
    exact fun hm => (hc.mem_or_mem hm).elim ha hb
  | succ n ih =>
    refine ⟨Ideal.mul_mem_left _ _ hb.mem, fun hm => ?_⟩
    obtain ⟨δ, hl, hd⟩ := h.detect hb
    apply (ih hd).notMem
    have := hl.fil hm
    rwa [δ.mul, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hb.mem)] at this

lemma reduced_mul (h : Flag H C) (hc : C.IsPrime)
    (hr : reduced_sym H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) := by
  have ha : Sharp H C n a := by simpa only [one_mul, pow_one] using hr 1
  induction m generalizing a b n with
  | zero =>
    rw [add_zero, mul_comm]
    exact scalar_mul h hc ((sharp_zero_iff h.le).mp hb) ha
  | succ m ih =>
    cases n with
    | zero =>
      rw [zero_add]
      exact scalar_mul h hc ((sharp_zero_iff h.le).mp ha) hb
    | succ n =>
      refine ⟨mul_mem_fil ha.mem hb.mem, fun hm => ?_⟩
      obtain ⟨δ, hl, hd⟩ := h.detect hb
      have hr' : reduced_sym H C (2*(n+1)) (a^2) := by
        intro r; rw [← pow_mul, ← mul_assoc, mul_comm r 2]; exact hr _
      apply (ih hr' hd (hr 2)).notMem
      have e : a^2 * δ b = a * δ (a*b) - a*b*δ a := by rw [δ.mul]; ring
      rw [e]
      apply Ideal.sub_mem
      · exact fil_mem_weaken (by omega) (mul_mem_fil ha.mem (hl.fil hm))
      · exact fil_mem_weaken (by omega) (mul_mem_fil hm (hl.fil ha.mem))

lemma reduced_of_sharp (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) :
    reduced_sym H C n a := by
  induction n generalizing a with
  | zero =>
    intro r
    rw [mul_zero, sharp_zero_iff h.le]
    exact fun hm => ((sharp_zero_iff h.le).mp ha) (hc.mem_of_pow_mem _ hm)
  | succ n ih =>
    obtain ⟨δ, hl, hd⟩ := h.detect ha
    intro r
    induction r with
    | zero =>
      rw [zero_mul, pow_zero, sharp_zero_iff h.le]
      exact fun hm => hc.ne_top (C.eq_top_iff_one.mpr hm)
    | succ r hr =>
      refine ⟨pow_mem_fil ha.mem _, fun hm => ?_⟩
      apply (reduced_mul h hc (ih hd) hr).notMem
      have hmem := hl.fil hm
      rwa [δ.pow_step, mul_assoc, Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero r)),
        mul_comm _ (δ a), show (r+1)*(n+1) = n + r*(n+1) + 1 by ring] at hmem

lemma sharp_product (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  reduced_mul h hc (reduced_of_sharp h hc ha) hb

/-! ## Separation and primality -/

lemma Neat.isPrime (h : Neat H) (ne : H ≠ ⊤) : H.IsPrime := by
  refine ⟨ne, fun {a b} hm => ?_⟩
  by_contra! hn
  obtain ⟨n, ha⟩ := exists_sharp P.proper hn.1
  obtain ⟨m, hb⟩ := exists_sharp P.proper hn.2
  exact (sharp_product (h.flag_m ne) inferInstance ha hb).notMem (le_fil hm)

instance instIsDomainA : IsDomain P.A := by
  have h : (⊥ : Ideal P.A).IsPrime := neat_bot.isPrime bot_ne_top
  have : NoZeroDivisors P.A := ⟨fun {_ _} => h.mem_or_mem⟩
  exact NoZeroDivisors.to_isDomain _

lemma Flag.product (h : Flag H C) (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  sharp_product h (h.right.isPrime ha.proper) ha hb

lemma Flag.pow (h : Flag H C) (ha : Sharp H C n a) (r : ℕ) :
    Sharp H C (r*n) (a^r) :=
  reduced_of_sharp h (h.right.isPrime ha.proper) ha r

/-! ## Order of an ideal -/

lemma Grade.mul (g : Grade H C n I) (h : Flag H C) (g' : Grade H C m J) :
    Grade H C (n+m) (I*J) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨b, hb, ht⟩ := g'.exists_sharp
  exact (h.product hs ht).grade (mul_le_fil g.le g'.le) (Ideal.mul_mem_mul ha hb)

lemma Grade.pow (g : Grade H C n I) (h : Flag H C) (r : ℕ) :
    Grade H C (r*n) (I^r) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  exact (h.pow hs r).grade (power_le_fil g.le r) (Ideal.pow_mem_pow ha r)

lemma Flag.pow_le_iff (h : Flag H C) {r : ℕ} (hr : 0 < r) :
    I ^ r ≤ fil H C (r*n) ↔ I ≤ fil H C n := by
  refine ⟨fun hi => ?_, fun hi => power_le_fil hi _⟩
  by_contra hn
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hn
  exact not_lt_of_ge ((g.pow h r).le_fil_iff.mp hi) (Nat.mul_lt_mul_of_pos_left hm hr)

lemma Grade.mul_le_iff (g : Grade H C n I) (h : Flag H C) :
    I * J ≤ fil H C m ↔ J ≤ fil H C (m-n) := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨r, hr, g'⟩ := exists_grade_of_not_le hn
    have := (g.mul h g').le_fil_iff.mp hi
    omega
  · intro hj
    exact (mul_le_fil g.le hj).trans (fil_anti (by omega))

/-! ## Order one -/

lemma Clean.sharp_section {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (le : H ≤ C) (ne : C ≠ ⊤) (ha : a ∈ C) :
    Sharp H C 1 a := by
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (proper_of_le (sup_le le (van_le.mpr ha)) ne)
  refine sharp_one_of_diff le ha hl ?_
  rw [hd]
  exact mt C.eq_top_iff_one.mpr ne

lemma Clean.of_sharp_one {c : ℕ} (h : Clean H c) (hs : Sharp H P.m 1 a) :
    Clean (H ⊔ van a) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨δ, hl, hd⟩ := (h.neat.flag_m he).detect hs
  apply h.section_of_diff _ hl
  exact not_not.mp ((sharp_zero_iff (le_m he)).mp hd)

lemma Clean.section_iff {c : ℕ} (h : Clean H c) (ne : H ≠ ⊤) :
    Clean (H ⊔ van a) (c+1) ↔ a ∉ fil H P.m 2 := by
  constructor
  · intro hs ha
    exact (h.sharp_section hs (le_m ne) P.proper (fil_le (le_m ne) (by decide) ha)).notMem ha
  · intro ha
    by_cases he : IsUnit a
    · rw [van_eq_top.mpr he, sup_top_eq]; exact clean_top
    exact h.of_sharp_one ⟨by rw [fil_one (le_m ne)]; exact he, ha⟩

lemma Flag.grade_one (h : Flag H I) (hlt : H ≠ I) (le : I ≤ C) (ne : C ≠ ⊤) :
    Grade H C 1 I := by
  have hf : I ≤ fil H C 1 := by rw [Resolution.fil_one (h.le.trans le)]; exact le
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords (proper_of_le le ne)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    rw [gen_empty v, sup_bot_eq] at he
    exact (hlt he).elim
  | inr hk =>
    obtain ⟨j⟩ := hk
    have hvj : v j ∈ I := he ▸ Submodule.mem_sup_right (mem_gen v j)
    obtain ⟨δ, hd⟩ := hv.diff (Sum.elim 0 1)
    have hl := logs_gen (z := z) (δ := δ) fun i => by
      rw [show δ (z i) = 0 from hd (.inl i)]
      exact Ideal.zero_mem _
    refine (sharp_one_of_diff (h.le.trans le) (le hvj) hl ?_).grade hf hvj
    rw [show δ (v j) = 1 from hd (.inr j)]
    exact mt C.eq_top_iff_one.mpr ne

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Modulo
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier
ideals on a subspace (`Cuts`). We will use these to organize the
arithmetic of controlled transforms and monomial factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {R : Type} [CommRing R] {H G I J I' J' : Ideal R}

variable {E : Ideal R} {a t : R}

lemma Clean.cuts {P : Place k} {H E : Ideal P.A} {c : ℕ}
    (h : Clean H c) (he : Clean E 1) (hs : Clean (H ⊔ E) (c+1)) :
    Cuts H E := by
  refine Cuts.of_prime he.exists_generator h.neat.isPrime fun ne le => ?_
  rw [sup_eq_left.mpr le] at hs
  exact Nat.succ_ne_self _ (hs.codim_unique h ne)

lemma Clean.cuts_bot {P : Place k} {E : Ideal P.A} (he : Clean E 1) :
    Cuts ⊥ E :=
  clean_bot.cuts he (by rw [bot_sup_eq]; exact he)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Move
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

Here we study the strict transform (`strict`) of a subspace
containing the center and the way clean flags transform.
Compatibility with a given resolution problem will be
additional conditions on the center, not baked into `Move`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

lemma clean_E : Clean s.E 1 := by
  by_cases h : s.C = ⊤
  · rw [s.E_passive h]; exact clean_top
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, e⟩ := hc h
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨i, v, hv, eq, _, _⟩ := s.changeCoord h hw.coord e
  have hi : Q.Coord (fun _ : Unit => v i) :=
    hv.left.restrict (Function.injective_of_subsingleton (fun _ : Unit => i))
  rw [E, ← eq, ← gen_const (ι := Unit)]
  simpa only [Nat.card_unique] using hi.clean

lemma cuts_E : Cuts ⊥ s.E := s.clean_E.cuts_bot

lemma exists_generator : ∃ e, van e = s.E := s.clean_E.exists_generator

lemma map_eq (le : H ≤ s.C) : H.map s.φ = s.E * s.strict H := by
  have := (s.cuts_E.factor ((Ideal.map_mono (f := s.φ) le).trans le_sup_right)).bot
  rwa [bot_sup_eq] at this

lemma strict_center : s.strict s.C = ⊤ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le_rfl, Ideal.mul_top]; rfl

lemma strict_bot : s.strict ⊥ = ⊥ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq bot_le, Ideal.map_bot]
  simp

lemma strict_top : s.strict ⊤ = ⊤ :=
  top_unique (s.strict_center.ge.trans (s.strict_mono le_top))

lemma proper_of_strict (hne : s.strict H ≠ ⊤) : H ≠ ⊤ :=
  fun e => hne (e ▸ s.strict_top)

lemma strict_sup (hi : I ≤ s.C) (hj : J ≤ s.C) :
    s.strict (I ⊔ J) = s.strict I ⊔ s.strict J := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (sup_le hi hj), Ideal.map_sup, Ideal.mul_sup, ← s.map_eq hi, ← s.map_eq hj]

lemma strict_van {t : P.A} {e t' : Q.A} (ht : t ∈ s.C) (he : van e = s.E)
    (eq : s.φ t = e * t') : s.strict (van t) = van t' := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (van_le.mpr ht), map_van, eq, van_mul, he]

lemma strict_gen {ι : Type} {z : ι → P.A} (le : gen z ≤ s.C)
    {e : Q.A} (he : van e = s.E) {v : ι → Q.A}
    (eq : ∀ i, s.φ (z i) = e * v i) :
    s.strict (gen z) = gen v := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le, map_gen, ← he]
  apply le_antisymm
  · apply gen_le.mpr
    intro i
    rw [Function.comp_apply, eq]
    exact Ideal.mul_mem_mul (mem_van _) (mem_gen v i)
  · rw [mul_comm, ← Ideal.le_quotBy_iff]
    refine gen_le.mpr fun i => mem_quotBy_van.mpr ?_
    rw [← eq]
    exact mem_gen (s.φ ∘ z) i

/-- Strict transform of a subspace containing the center,
together with transversal parameters and the exceptional divisor. -/
lemma transverse {r : ℕ} (hc : Clean s.C r) (le : H ≤ s.C)
    (h : Clean H c) (j : Clean J d)
    (hj : Clean (H ⊔ J) (c+d)) (cj : Clean (s.C ⊔ J) (r+d)) :
    Clean (s.strict H ⊔ J.map s.φ) (c+d) ∧
      Clean ((s.strict H ⊔ J.map s.φ) ⊔ s.E) (c+d+1) := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs, ← Ideal.map_sup, s.E_passive hs, sup_top_eq]
    exact ⟨s.passive_clean hs hj, clean_top⟩
  by_cases ej : J = ⊤
  · rw [ej, Ideal.map_top, sup_top_eq, top_sup_eq]; exact ⟨clean_top, clean_top⟩
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le hs)
  obtain ⟨κ, _, t, card, eq, _⟩ := hc.extend hs hz le
  have et : gen (Sum.elim z t) = s.C := (gen_elim ..).trans eq
  obtain ⟨w, _, rfl⟩ := j ej
  have hzw : P.Coord (Sum.elim (Sum.elim z t) w) :=
    cj.coord (sup_proper hs ej) (by rw [gen_elim, et])
      (by rw [Nat.card_sum, Nat.card_sum, card, Nat.card_fin])
  obtain ⟨(i|i), v, hv, he, hi, he'⟩ := s.changeCoord hs hzw et
  · -- a defining equation of H is exceptional: strict H is empty.
    have : s.strict (gen z) = ⊤ := by
      apply s.cuts_E.cancel_eq
      rw [← s.map_eq le, Ideal.mul_top]
      refine le_antisymm (Ideal.map_mono le) ?_
      rw [E, ← he, ← hi]
      exact van_le.mpr (Ideal.mem_map_of_mem _ (mem_gen z i))
    rw [this, top_sup_eq, top_sup_eq]
    exact ⟨clean_top, clean_top⟩
  · let v' := v ∘ Sum.inl
    have ht : s.strict (gen z) = gen v' :=
      s.strict_gen le he fun i' => he' (.inl i') (by simp)
    rw [ht, map_gen, E, ← he]
    have h' := coord_pick hv i
    constructor
    · simpa only [gen_elim, Nat.card_sum, Nat.card_fin] using h'.left.clean
    · simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using h'.clean

lemma clean_pair (h : Clean H c) (le : H ≤ s.C) :
    Clean (s.strict H) c ∧ Clean (s.strict H ⊔ s.E) (c+1) := by
  obtain ⟨_, hc⟩ := s.neat
  simpa only [Ideal.map_bot, sup_bot_eq, add_zero] using
    s.transverse hc le h clean_bot (by simpa) (by simpa)

lemma clean_strict (h : Clean H c) (le : H ≤ s.C) : Clean (s.strict H) c :=
  (s.clean_pair h le).1

lemma neat_strict (h : Neat H) (le : H ≤ s.C) : Neat (s.strict H) :=
  let ⟨_, hh⟩ := h
  (s.clean_strict hh le).neat

lemma cuts_strict (h : Neat H) (le : H ≤ s.C) : Cuts (s.strict H) s.E :=
  let ⟨_, h⟩ := h
  let ⟨h', h''⟩ := s.clean_pair h le
  h'.cuts s.clean_E h''

lemma grade_E (hs : s.C ≠ ⊤) (h : Neat H) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤) :
    Grade (s.strict H) Q.m 1 s.E := by
  obtain ⟨_, h⟩ := h
  obtain ⟨h', h''⟩ := s.clean_pair h le
  obtain ⟨e, he⟩ := s.exists_generator
  have hm : e ∈ Q.m := le_m (s.E_proper hs) (van_le.mp he.le)
  rw [← he] at h'' ⊢
  exact grade_van.mpr (h'.sharp_section h'' (le_m ne) Q.proper hm)

/-! ## Controlled transform -/

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma carries_ctrl (hi : I ≤ fil H s.C n) :
    s.Carries H n I (s.ctrl H n I) := by
  obtain ⟨e, he⟩ := (s.cuts_E.pow n).exists_generator
  unfold Carries ctrl
  rw [← he]
  apply factor_van
  rw [he]
  refine (Ideal.map_mono hi).trans ?_
  rw [fil, Ideal.map_sup, Ideal.map_pow]
  exact sup_le_sup s.map_le_strict le_rfl

lemma carries_strict (hi : I ≤ s.C) : s.Carries H 1 I (s.strict I) := by
  unfold Carries; rw [pow_one, s.map_eq hi]

namespace Carries

variable {s}

lemma ctrl_eq (hc : s.Carries H n I I') (h : Neat H) (le : H ≤ s.C) :
    s.ctrl H n I = s.strict H ⊔ I' := by
  unfold Carries Same at hc
  rw [ctrl, hc, ((s.cuts_strict h le).pow n).quot_mul]

end Carries

/-! ## Compatibility with clean orders -/

/-- Transform a center bound along an intermediate smooth ideal. -/
lemma ctrl_le_fil (h : Neat H) (le : H ≤ s.C)
    (hj : J ≤ s.C) (hi : I ≤ fil H J n) :
    s.ctrl H n I ≤ fil (s.strict H) (s.strict J) n := by
  have hc : s.Carries H n (fil H J n) (s.strict J ^ n) := by
    rw [fil]
    apply Carries.change (I := J ^ n) (I' := s.strict J ^ n)
    · simpa only [mul_one] using (s.carries_strict (H := H) hj).pow n
    · exact Same.add_left
    · rfl
  exact (s.ctrl_mono hi).trans (hc.ctrl_eq h le).le

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Border
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings border

We use a label for each hypersurface of the border. An elementary
step retains all labels (as strict transforms) and appends a new
label for the exceptional divisor, even when empty. In particular
we have an unambiguous notion of the old border.

When studying a resolution problem carried by a smooth subspace,
some labels are frozen: the subspace is contained in those walls
and transverse to the rest. Centers can be thought of as the
same sort of subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

variable {B : Border P}

namespace Meets

lemma cuts (h : Meets B F H c) (hi : i ∉ F) : Cuts H (B.wall i) :=
  h.clean.cuts (B.clean_wall _) (h.clean_wall hi)

lemma grade (h : Meets B F H c) (hi : i ∉ F)
    (le : H ≤ C) (ne : C ≠ ⊤) (mem : B.wall i ≤ C) :
    Grade H C 1 (B.wall i) := by
  obtain ⟨t, ht⟩ := (B.clean_wall i).exists_generator
  rw [← ht, grade_van]
  exact h.clean.sharp_section (by rw [ht]; exact h.clean_wall hi) le ne
    (van_le.mp (ht.le.trans mem))

end Meets

/-! ## Crossing a border with a move -/

lemma Move.strict_sup_finset (s : Move P Q) {ι : Type} (T : Finset ι)
    (I : ι → Ideal P.A) (h : ∀ i ∈ T, I i ≤ s.C) :
    s.strict (T.sup I) = T.sup (s.strict ∘ I) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact s.strict_bot
  | insert i T hi ih =>
    have ht : ∀ j ∈ T, I j ≤ s.C := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sup_insert,
      s.strict_sup (h i (by simp)) (Finset.sup_le ht), ih ht]
    rfl

namespace Border

lemma after_past (B : Border P) (s : Move P Q) (S : Finset ℕ)
    (i : ℕ) (hi : B.n+1 ≤ i) : B.after s S i = ⊤ := by
  rw [after, ite_eq_right (show i ≠ B.n by omega), B.past i (by omega),
    s.strict_top, Ideal.map_top, ite_self]

lemma center_max (B : Border P) : B.Center B.active P.m :=
  let ⟨_, h⟩ := P.neat_m
  ⟨_, fits_max h⟩

variable {s : Move P Q}

lemma Center.after_zone_strict (hc : B.Center S s.C) (le : T ⊆ S) :
    T.sup (B.after s S) = s.strict (B.zone T) := by
  rw [zone, s.strict_sup_finset T _ (fun i hi => hc.wall_le (le hi))]
  exact Finset.sup_congr rfl fun i hi => hc.after_strict (le hi)

lemma after_transverse (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) (hn : B.n ∉ T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) ∧
      Clean (s.strict H ⊔ T.sup (B.after s S) ⊔ s.E) (c+T.card+1) := by
  let L := T ∩ S
  let R := T \ S
  have ls : L ⊆ S := Finset.inter_subset_right
  have dr : Disjoint S R := Finset.disjoint_sdiff
  have lr : Disjoint L R := dr.mono_left ls
  have eq : L ∪ R = T := by ext; simp [L, R]; tauto
  have hz : B.zone L ≤ s.C := B.zone_le.mpr fun i hi => hc.wall_le (ls hi)
  rw [← eq, Finset.sup_union, hc.after_zone_strict ls, after_zone_map s dr
    (fun hi => hn (Finset.sdiff_subset hi)), ← sup_assoc, ← s.strict_sup le hz,
    Finset.card_union_of_disjoint lr, ← add_assoc]
  obtain ⟨_, hc⟩ := hc
  refine s.transverse hc.clean (sup_le le hz)
    (h L (ht.mono_right Finset.inter_subset_left)) (B.clean_zone R) ?_ (hc.meets R dr)
  rw [sup_assoc, ← B.zone_union, add_assoc, ← Finset.card_union_of_disjoint lr, eq]
  exact h T ht

lemma after_meets (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) := by
  by_cases hn : B.n ∈ T
  · have hh := (after_transverse hc h le
      (ht.mono_right (Finset.erase_subset B.n T)) (Finset.notMem_erase _ _)).2
    rw [← Finset.insert_erase hn, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
      ← add_assoc, Finset.sup_insert, show B.after s S B.n = _ from ite_eq_left rfl,
      sup_comm s.E, ← sup_assoc]
    exact hh
  exact (after_transverse hc h le ht hn).1

lemma after_clean (hc : B.Center S s.C) (T : Finset ℕ) :
    Clean (T.sup (B.after s S)) T.card := by
  simpa only [s.strict_bot, bot_sup_eq, zero_add] using
    after_meets (T := T) hc fits_bot.meets bot_le (by simp)

end Border

variable {B' : Border Q} {s : Move P Q}

lemma Border.Center.exists_cross (hc : B.Center S s.C) :
    ∃ B', Cross B B' s S :=
  ⟨⟨_, _, B.after_past s S, Border.after_clean hc⟩, hc, rfl, rfl⟩

namespace Cross

lemma zone_strict (x : Cross B B' s S) (le : T ⊆ S) :
    B'.zone T = s.strict (B.zone T) := by
  rw [Border.zone, x.wall, x.center.after_zone_strict le]

lemma meets (x : Cross B B' s S) (h : Meets B F H c) (le : H ≤ s.C) :
    Meets B' F (s.strict H) c := by
  intro T ht
  rw [Border.zone, x.wall]
  exact Border.after_meets x.center h le ht

lemma fits (x : Cross B B' s S) (h : Fits B F H c) (le : H ≤ s.C) :
    Fits B' F (s.strict H) c where
  labels := h.labels.trans x.labels
  le := B'.zone_le.mpr fun _ hi =>
    (x.wall_le_strict (B.mem_labels.mp (h.labels hi)).ne).trans (s.strict_mono (h.wall_le hi))
  meets := x.meets h.meets le

end Cross

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Derivative
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative ideals

Build derivative ideals relative to a clean space, for the coefficient
step of resolution. They detect order; also a division lemma along
a hypersurface of contact.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A}
  {n m : ℕ} {δ : P.Diff}


lemma Grade.derivative (g : Grade H C (n+1) I) (h : Flag H C) :
    Grade H C n (D H I) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨δ, hl, hd⟩ := h.detect hs
  exact hd.grade (D_le_fil g.le) (hl.mem_D ha)

lemma Flag.D_le_iff (h : Flag H C) (hn : 0 < n) :
    D H I ≤ fil H C n ↔ I ≤ fil H C (n+1) := by
  refine ⟨fun hi => ?_, D_le_fil⟩
  by_contra hi'
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hi'
  cases m with
  | zero =>
    have := g.le_fil_iff.mp (le_D.trans hi)
    omega
  | succ m =>
    have := (g.derivative h).le_fil_iff.mp hi
    omega

lemma Flag.jets_le_iff (h : Flag H C) (hm : 0 < m) :
    jets H n I ≤ fil H C m ↔ I ≤ fil H C (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [jets_succ, h.D_le_iff hm, ih (Nat.succ_pos _), Nat.add_right_comm m 1 n]
    rfl

lemma Flag.detect_order (h : Flag H C) :
    I ≤ fil H C (n+1) ↔ jets H n I ≤ C := by
  rw [Nat.add_comm, ← h.jets_le_iff Nat.one_pos, h.fil_one]

lemma Flag.detect_order' (h : Flag H C) (hn : 0 < n) :
    I ≤ fil H C n ↔ jets H (n-1) I ≤ C := by
  cases n with
  | zero => omega
  | succ n => exact h.detect_order

lemma Neat.jets_maximal (h : Neat H) (ne : H ≠ ⊤) :
    jets H n I = ⊤ ↔ ¬ I ≤ fil H P.m (n+1) := by
  rw [(h.flag_m ne).detect_order, le_m_iff, not_ne_iff]

lemma Clean.exists_contact {c : ℕ} (h : Clean H c) (hn : 0 < n)
    (hi : ¬ I ≤ fil H P.m (n+1)) :
    ∃ t ∈ jets H (n-1) I, Clean (H ⊔ van t) (c+1) := by
  have ne : H ≠ ⊤ := fun e => hi (by rw [e, fil_top_left]; exact le_top)
  by_contra! bad
  apply hi
  rw [show n+1 = 2 + (n-1) by omega, ← (h.neat.flag_m ne).jets_le_iff (by decide)]
  intro t ht
  by_contra hh
  exact bad t ht ((h.section_iff ne).mpr hh)

lemma Clean.mem_jets_of_pow {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (hi : H ≤ I)
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  by_cases it : I = ⊤
  · exact le_jets (by rw [it]; trivial)
  have ane : van a ≠ ⊤ := fun e =>
    (le_m it ha) ((van_eq_top.mp e).pow n)
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (sup_proper (proper_of_le hi it) ane)
  exact hl.mem_jets_of_pow (by rw [hd]; exact isUnit_one) ha

/-! ## Division lemma -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Lift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting derivations through moves

If `e` is exceptional, the multiple `e δ` of each derivation lifts.
This gives the two inclusions needed for the coefficient-ideal step:

* transforming derivatives gives part of the derivative ideal
  for the transformed problem;
* differential containments between adjacent coefficient levels
  persist in lifted directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J K : Ideal P.A}
  {δ : P.Diff} {δ' : Q.Diff}

namespace Move

variable (s : Move P Q)

variable {e : Q.A}

lemma lifts_passive (h : s.C = ⊤) (he : van e = s.E) (δ : P.Diff) :
    ∃ δ', s.Lifts e δ δ' := by
  obtain ⟨w, hw⟩ := (P.coord_empty (0 : Empty → P.A)).exists_chart
  let z := Sum.elim (0 : Empty → P.A) w
  obtain ⟨δ', hd⟩ := (s.passive h hw.coord).diff (fun i => e * s.φ (δ (z i)))
  exact ⟨δ', s.lifts_of_coords he hw hd⟩

lemma lift (he : van e = s.E) (δ : P.Diff) : ∃ δ', s.Lifts e δ δ' := by
  by_cases h : s.C = ⊤
  · exact s.lifts_passive h he δ
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, eq⟩ := hc h
  obtain ⟨w, hw⟩ := hz.exists_chart
  obtain ⟨i,v,hv,hi,hi',hj⟩ := s.changeCoord h hw.coord eq
  obtain ⟨q,hq⟩ := mem_van_iff.mp (show e ∈ van (v i) from van_le.mp (he.trans hi.symm).le)
  let a j := if j = i then e * s.φ (δ (z i))
    else q * (s.φ (δ (z j)) - v j * s.φ (δ (z i)))
  obtain ⟨δ', hd⟩ := hv.diff (Sum.elim a (fun j => e * s.φ (δ (w j))))
  refine ⟨δ', s.lifts_of_coords he hw ?_⟩
  rintro (j|j)
  · have di : δ' (v i) = e * s.φ (δ (z i)) :=
      (hd (.inl i)).trans (ite_eq_left rfl)
    change δ' (s.φ (z j)) = e * s.φ (δ (z j))
    by_cases hji : j = i
    · rw [hji, hi']; exact di
    rw [hj j hji, δ'.mul, di, show δ' (v j) = a j from hd (.inl j)]
    dsimp only [a]; rw [ite_eq_right hji, hq]; ring
  · exact hd (.inr j)

variable {s}

lemma generator_ne (he : van e = s.E) : e ≠ 0 := fun hz =>
  one_ne_zero (s.cuts_E.cancel_mem (a := 1) he (by rw [hz, zero_mul]; exact rfl))

lemma Lifts.unit (hd : s.Lifts e δ δ') {t : P.A} {t' : Q.A}
    (u : IsUnit (δ t)) (eq : s.φ t = e*t') (ht : ¬ IsUnit t') :
    IsUnit (δ' t') := by
  have hm := hd.logs hd.mem
  rw [← hd.exceptional] at hm
  obtain ⟨q,hq⟩ := mem_van_iff.mp hm
  have ha : s.φ (δ t) = δ' t' + t' * q := by
    apply mul_left_cancel₀ (s.generator_ne hd.exceptional)
    rw [← hd.eq, eq, δ'.mul, hq, mul_add, mul_left_comm t']
  have hb := u.map s.φ
  rw [ha] at hb
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hb).resolve_right
    (fun hw => ht (isUnit_of_mul_isUnit_left hw))

variable (s) {n : ℕ}

/-- Transforming a derivative ideal gives a subideal of
the derivative ideal of the transform. -/
lemma ctrl_D_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C (n+1)) :
    s.ctrl H n (D H I) ≤ D (s.strict H) (s.ctrl H (n+1) I) := by
  let I' := s.ctrl H (n+1) I
  let L := D (s.strict H) I'
  have hlo : s.strict H ≤ L := s.le_ctrl.trans le_D
  have cut := s.cuts_strict h le
  suffices hv : (D H I).map s.φ ≤ s.strict H ⊔ s.E ^ n * L by
    change _ ≤ L
    calc
      _ ≤ (s.strict H ⊔ s.E ^ n * L).quotBy (s.E ^ n) :=
        Ideal.quotBy_mono (sup_le le_sup_left hv) le_rfl
      _ = L := by rw [(cut.pow n).quot_mul, sup_eq_right.mpr hlo]
  obtain ⟨e,he⟩ := s.exists_generator
  have hm : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * I' := (s.carries_ctrl hi).same.le
  rw [Ideal.map_le_iff_le_comap]
  apply D_le
  · rw [← Ideal.map_le_iff_le_comap]
    exact hm.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_D))
  · intro δ hl x hx
    obtain ⟨δ',hd⟩ := s.lift he δ
    have hl' := hd.logs_strict hl
    have df : DiffIn δ' I' L := ⟨le_D, fun _ => hl'.mem_D⟩
    change s.φ (δ x) ∈ s.strict H ⊔ s.E ^ n * L
    apply (cut.mul_mem_iff he).mp
    rw [← hd.eq, ← mul_assoc, ← pow_succ']
    exact ((df.mul (hd.logs.pow _)).add hl').send (hm (Ideal.mem_map_of_mem _ hx))

lemma ctrl_jets_le (h : Neat H) (le : H ≤ s.C) (hi : I ≤ fil H s.C n)
    {r : ℕ} (hr : r ≤ n) :
    s.ctrl H (n-r) (jets H r I) ≤ jets (s.strict H) r (s.ctrl H n I) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [jets_succ, jets_succ]
    have eq : n-(r+1) + 1 = n-r := by omega
    refine (s.ctrl_D_le h le (by rw [eq]; exact jets_le_fil hi r)).trans ?_
    rw [eq]
    exact D_mono (ih (by omega))

/-- The order cannot increase through the marked level.
The nonemptiness condition is about the subspace. -/
lemma order_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (ne : s.strict H ≠ ⊤)
    {r : ℕ} (hr : r ≤ n+1)
    (ho : s.ctrl H n I ≤ fil (s.strict H) Q.m r) :
    I ≤ fil H P.m r := by
  cases r with
  | zero => rw [fil_zero]; exact le_top
  | succ r =>
    apply not_not.mp
    rw [← h.jets_maximal (s.proper_of_strict ne)]
    intro he
    rw [((s.neat_strict h le).flag_m ne).detect_order] at ho
    have hn := (s.ctrl_jets_le h le hi (show r ≤ n by omega)).trans ho
    rw [he, s.ctrl_top] at hn
    exact Q.proper (top_unique hn)

lemma order_le_passive (hs : s.C = ⊤) (h : Neat H)
    (ne : H.map s.φ ≠ ⊤) (ho : I.map s.φ ≤ fil (H.map s.φ) Q.m n) :
    I ≤ fil H P.m n := by
  apply s.order_le (n := n) h (by rw [hs]; exact le_top)
    (by rw [hs, fil_top_right]; exact le_top)
    (by rwa [s.strict_passive hs]) (Nat.le_succ _)
  rw [ctrl, s.strict_passive hs, s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]
  exact sup_le le_fil ho

/-- A contact element transforms to a contact element
(the jets condition). -/
lemma jets_ratio (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (hn : 0 < n)
    {t : P.A} (ht : t ∈ jets H (n-1) I)
    {t' : Q.A} (he : van e = s.E) (eq : s.φ t = e*t') :
    t' ∈ jets (s.strict H) (n-1) (s.ctrl H n I) := by
  apply s.ctrl_jets_le h le hi (Nat.sub_le _ _)
  rw [show n-(n-1) = 1 by omega, ctrl, pow_one, ← he, mem_quotBy_van, ← eq]
  exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _ ht)

variable {s}

/-- A differential containment for adjacent levels of a coefficient
system is preserved. -/
lemma Lifts.diffIn (hd : s.Lifts e δ δ') (h : Neat H) (le : H ≤ s.C)
    (hl : Logs δ H)
    (hi : I ≤ fil H s.C (n+1)) (hj : J ≤ fil H s.C n)
    (d : DiffIn δ I (I ⊔ J)) :
    DiffIn δ' (s.ctrl H (n+1) I)
      (s.ctrl H (n+1) I ⊔ s.ctrl H n J) := by
  let I' := s.ctrl H (n+1) I
  let J' := s.ctrl H n J
  let K := I' ⊔ J'
  have im : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * K :=
    (s.carries_ctrl hi).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_left))
  have jm : J.map s.φ ≤ s.strict H ⊔ s.E ^ n * K :=
    (s.carries_ctrl hj).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_right))
  have lo : s.strict H ≤ K := s.le_ctrl.trans le_sup_left
  suffices d' : DiffIn δ' (I.map s.φ) (s.strict H ⊔ s.E ^ (n+1) * K) by
    have := (((hd.logs_strict hl).diffIn.mono le_sup_left).sup d').quotBy (hd.logs.pow (n+1))
    rw [((s.cuts_strict h le).pow _).quot_mul, sup_eq_right.mpr lo] at this
    exact this
  have hm : (I ⊔ J).map s.φ ≤ s.strict H ⊔ s.E ^ n * K := by
    rw [Ideal.map_sup]
    exact sup_le (im.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_rfl))) jm
  apply DiffIn.of_map _ im
  intro x hx
  rw [hd.eq, pow_succ', mul_assoc]
  exact ((s.cuts_strict h le).mul_mem_iff hd.exceptional).mpr
    (hm (Ideal.mem_map_of_mem _ (d.send hx)))

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Problem
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resolution game at a place

A problem records two ideals: ambient equations for a smooth subspace,
and a marked ideal on it (represented upstairs). Two problems are
equivalent if they have the same permissible centers and this remains
true after any sequence of permissible moves.

This local formulation means we need only elementary places and moves,
even though the equivalence ultimately serves a global glueing role.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

variable {p}

lemma neat_turn (h : Neat p.H) (a : p.Accept s.C) : Neat (p.turn s).H :=
  s.neat_strict h a.le

lemma fit_turn (h : Fits B F p.H c) (x : Cross B B' s S) (a : p.Accept s.C) :
    Fits B' F (p.turn s).H c :=
  x.fits h a.le

lemma hit_of_turn (h : Neat p.H) (a : p.Accept s.C) (b : (p.turn s).Hit) : p.Hit :=
  ⟨le_m (s.proper_of_strict b.proper),
    s.order_le h a.le a.order b.proper (Nat.le_succ _) b.order⟩

lemma accept_jets (h : Neat p.H) (hc : Neat C) :
    p.Accept C ↔ jets p.H ((m:ℕ)-1) p.I ≤ C := by
  constructor
  · intro a
    exact ((a.flag h hc).detect_order' m.pos).mp a.order
  · intro hi
    have le := p.le.trans (le_jets.trans hi)
    exact ⟨le, (Flag.detect_order' ⟨h,hc,le⟩ m.pos).mpr hi⟩

variable {W : Ideal P.A}

lemma Pure.le_of_accept (hp : p.Pure W) (a : p.Accept C) (hc : Neat C) : W ≤ C := by
  by_cases ne : C = ⊤
  · rw [ne]; exact le_top
  intro x hx
  exact (hc.isPrime ne).mem_of_pow_mem m
    (a.sub (hp.eq.ge (pow_le_fil (Ideal.pow_mem_pow hx m))))

lemma Pure.grade (hp : p.Pure W) (h : Neat p.H) (hlt : p.H ≠ W)
    (a : p.Accept C) (hc : Neat C) (ne : C ≠ ⊤) :
    Grade p.H C m p.I := by
  have g := (hp.accept.flag h hp.neat).grade_one hlt (hp.le_of_accept a hc) ne
  rw [hp.eq]
  apply Grade.sup_left
  simpa only [mul_one] using g.pow (a.flag h hc) m

end Problem

namespace Similar

lemma hit (h : Similar B p q) : p.Hit ↔ q.Hit := h.accept B.center_max

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Bound
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded problems

Assign weights to border labels, zero on the frozen ones.
A problem with bound r has a factorization with this border
monomial, the residual ideal having order at most r on the
cosupport.

Suitably controlled moves update this factorization, with the
residual ideal transforming at any marking subject to compatibility.
We will use this calculation both when lowering the bound and
later when stripping off monomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

variable {H : Ideal P.A}

lemma Flag.grade_prod (h : Flag H C) (ne : C ≠ ⊤) {ι : Type}
    (t : Finset ι) (d : ι → ℕ) (I : ι → Ideal P.A) (g : ∀ i ∈ t, Grade H C (d i) (I i)) :
    Grade H C (∑ i ∈ t, d i) (∏ i ∈ t, I i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact grade_top h.le ne
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (g i (by simp)).mul h (ih fun j hj => g j (Finset.mem_insert_of_mem hj))

lemma Fits.cuts_mon (h : Fits B F H c) (hw : NullWeights w F) : Cuts H (B.mon w) := by
  apply Cuts.prod
  intro i _
  by_cases hi : i ∈ F
  · rw [hw i hi, pow_zero]; exact Cuts.one
  exact (h.meets.cuts hi).pow _

lemma Fits.grade_mon (h : Fits B F H c) (hw : NullWeights w F)
    (hc : B.Center S C) (le : H ≤ C) (ne : C ≠ ⊤) :
    Grade H C (weight w S) (B.mon w) := by
  have flag : Flag H C := ⟨h.neat, hc.neat, le⟩
  rw [weight_ite w hc.labels]
  apply flag.grade_prod ne
  intro i _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    by_cases hf : i ∈ F
    · rw [hw i hf, pow_zero, Ideal.one_eq_top]
      exact grade_top le ne
    simpa only [mul_one] using (h.meets.grade hf le ne (hc.wall_le hi)).pow flag (w i)
  · have g := (grade_zero_iff le).mpr ((hc.wall_le_iff ne).not.mpr hi)
    rw [ite_eq_right hi]
    simpa only [mul_zero] using g.pow flag (w i)

lemma Cross.map_mon (x : Cross B B' s S) (w : ℕ → ℕ) :
    (B.mon w).map s.φ = s.E ^ weight w S * ∏ i ∈ B.labels, B'.wall i ^ w i := by
  change (Ideal.mapHom s.φ) (B.mon w) = _
  rw [Border.mon, map_prod, weight_ite w x.center.labels, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  change ((B.wall i ^ w i).map s.φ) = _
  rw [Ideal.map_pow]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, x.strict h, s.map_eq (x.center.wall_le h), mul_pow]
  · rw [ite_eq_right h, pow_zero, one_mul, x.map (B.mem_labels.mp hi).ne h]

lemma Cross.reweighted (x : Cross B B' s S) {a m : ℕ}
    (hle : s.C ≠ ⊤ → m ≤ weight w S + a) :
    (B.mon w).map s.φ * s.E ^ a =
      s.E ^ m * B'.mon (reweight w B.n S m a) := by
  rw [x.map_mon, Border.mon, x.labels_eq, Finset.prod_insert B.fresh,
    x.new, reweight_new, mul_right_comm, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => by
    rw [reweight_old (B.mem_labels.mp hi).ne])
  by_cases e : s.C = ⊤
  · rw [s.E_passive e, ← Ideal.one_eq_top, one_pow, one_pow]
  rw [Nat.add_sub_of_le (hle e)]

namespace Problem

variable {r : ℕ}

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma factor : Same p.H p.I (B.mon w * p.residual B w) := by
  have := (h.fit.cuts_mon h.null).factor h.divides
  rw [sup_eq_right.mpr p.le] at this
  exact this

lemma order_iff (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ p.residual B w ≤ fil p.H C (n - weight w S) := by
  by_cases ne : C = ⊤
  · simp only [ne, fil_top_right, le_top]
  exact h.factor.fil_iff.trans
    ((h.fit.grade_mon h.null hc le ne).mul_le_iff ⟨h.neat,hc.neat,le⟩)

lemma residual_order (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.residual B w ≤ fil p.H C n ↔ p.I ≤ fil p.H C (weight w S + n) := by
  rw [h.order_iff hc le, Nat.add_sub_cancel_left]

lemma weight_add (a : p.Accept C) (hc : B.Center S C) (ne : C ≠ ⊤) :
    (m:ℕ) ≤ weight w S + r := by
  by_contra! lt
  exact h.low_of_accept a ne ((h.residual_order hc a.le _).mpr
    (a.order.trans (fil_anti lt)))

variable {a : ℕ}

lemma factor_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).I = (p.turn s).H ⊔
      B'.mon (reweight w B.n S m a) * s.ctrl p.H a (p.residual B w) := by
  refine Move.Carries.ctrl_eq ?_ h.neat ha.le
  unfold Move.Carries
  refine ((h.factor.map s.φ).mono s.map_le_strict).trans ?_
  rw [Ideal.map_mul, ← mul_assoc, ← x.reweighted hle, mul_assoc]
  exact (s.carries_ctrl hj).same.mul_left _

lemma residual_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).residual B' (reweight w B.n S m a) =
      s.ctrl p.H a (p.residual B w) := by
  have fit := fit_turn h.fit x ha
  rw [residual, h.factor_turn x ha hj hle, (fit.cuts_mon h.null_turn).quot_mul]
  exact sup_eq_right.mpr s.le_ctrl

lemma turn_of_order (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a)
    (ord : s.strict p.H ≠ ⊤ →
      s.ctrl p.H a (p.residual B w) ≤ fil (s.strict p.H) Q.m (r+1) →
        p.residual B w ≤ fil p.H P.m (r+1)) :
    (p.turn s).Bound B' F c (reweight w B.n S m a) r where
  fit := fit_turn h.fit x ha
  null := h.null_turn
  divides := by
    rw [h.factor_turn x ha hj hle]
    exact sup_le_sup le_rfl Ideal.mul_le_left
  low hit := by
    rw [h.residual_turn x ha hj hle]
    exact mt (ord hit.proper) (h.low (hit_of_turn h.neat ha hit))

lemma turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C r) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r :=
  h.turn_of_order x ha hj (h.weight_add ha x.center)
    (fun ne => s.order_le h.neat ha.le hj ne le_rfl)

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Contact
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permitted centers and contact

The goal is to obtain a problem which is not Bad, using only Permitted
centers. The gentle mode is used with mark 1 and asks for a transverse
section at the end instead of empty cosupport. In this mode centers
must avoid points with a transverse section.

Simple problems admit a contact section; we allow an exceptional set of
labels for transversality, which will shrink.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable (p)

variable {p} {t : P.A}

lemma Accept.topJet (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : p.topJet ≤ C :=
  (accept_jets h hc).mp a

lemma Simple.contact (hs : p.Simple) (h : Clean p.H c) :
    p.Contact B B.labels c := by
  by_cases ne : p.H = ⊤
  · exact contact_empty ne
  obtain ⟨t, ht, hc⟩ := h.exists_contact m.pos (hs ne)
  exact ⟨t, ht, meets_of_subset B.active_subset hc⟩

lemma section_iff {H : Ideal P.A} (h : Fits B F H c) (ne : H ≠ ⊤) :
    Meets B F (H ⊔ van t) (c+1) ↔ t ∉ B.deep H := by
  rw [meets_iff]
  have iffT (T) (ht : T ⊆ B.active) (hd : Disjoint F T) :
      Clean (H ⊔ van t ⊔ B.zone T) (c+1+T.card) ↔
        t ∉ fil (H ⊔ B.zone T) P.m 2 := by
    rw [sup_right_comm, add_right_comm]
    exact (h.meets T hd).section_iff (sup_proper ne (B.zone_proper.mpr ht))
  constructor
  · intro hm
    have ht := Finset.sdiff_subset (s := B.active) (t := F)
    have hd := Finset.disjoint_sdiff (s := F) (t := B.active)
    have e : F ∪ B.active \ F = B.active := Finset.union_sdiff_of_subset (h.active ne)
    rw [Border.deep, ← e, B.zone_union, ← sup_assoc, sup_eq_left.mpr h.le]
    exact (iffT _ ht hd).mp (hm _ ht hd)
  · exact fun hn _ ht hd => (iffT _ ht hd).mpr fun he =>
      hn (fil_mono (sup_le_sup le_rfl (B.zone_mono ht)) le_rfl he)

lemma contact_iff (h : Fits B F p.H c) :
    p.Contact B F c ↔ (p.H ≠ ⊤ → ¬ p.topJet ≤ B.deep p.H) := by
  constructor
  · rintro ⟨t,ht,hm⟩ ne le
    exact (section_iff h ne).mp hm (le ht)
  · intro hn
    by_cases ne : p.H = ⊤
    · exact contact_empty ne
    obtain ⟨t,ht,ht'⟩ := SetLike.not_le_iff_exists.mp (hn ne)
    exact ⟨t,ht,(section_iff h ne).mpr ht'⟩

lemma contact_of_not_bad (h : Fits B F p.H c) (hb : ¬ p.Bad B gentle) :
    p.Contact B F c := by
  refine (contact_iff h).mpr fun ne le => hb ⟨?_, fun _ => le_jets.trans le⟩
  exact (accept_jets h.neat P.neat_m).mpr (le.trans (fil_le
    (sup_le (le_m ne) (le_m (B.zone_proper.mpr le_rfl))) (by decide : 0 < 2)))

lemma Contact.not_bad (hc : p.Contact B F c) (h : Fits B F p.H c)
    (hg : gentle) (hm : m = 1) :
    ¬ p.Bad B gentle := by
  subst m
  exact fun hb => (contact_iff h).mp hc hb.1.proper (hb.2 hg)

lemma Accept.contact_ratio (a : p.Accept s.C) (h : Neat p.H)
    (ht : t ∈ p.topJet) {e : Q.A} (he : van e = s.E) :
    ∃ t' ∈ (p.turn s).topJet, s.φ t = e*t' ∧
      s.strict (p.H ⊔ van t) = (p.turn s).H ⊔ van t' := by
  have hm := a.topJet h s.neat ht
  obtain ⟨t',eq⟩ := s.exists_ratio hm he
  refine ⟨t',s.jets_ratio h a.le a.order m.pos ht he eq,eq,?_⟩
  rw [s.strict_sup a.le (van_le.mpr hm), s.strict_van hm he eq]
  rfl

lemma Contact.turn (hc : p.Contact B R c) (h : Neat p.H)
    (x : Cross B B' s S) (a : p.Accept s.C) :
    (p.turn s).Contact B' R c := by
  obtain ⟨t,ht,hm⟩ := hc
  obtain ⟨e,he⟩ := s.exists_generator
  obtain ⟨t',ht',_,eq⟩ := a.contact_ratio h ht he
  refine ⟨t',ht',?_⟩
  rw [← eq]
  exact x.meets hm (sup_le a.le (van_le.mpr (a.topJet h s.neat ht)))

lemma Contact.remove (hc : p.Contact B (insert i R) c) (h : Fits B F p.H c)
    (le : F ⊆ R) (hb : i ∈ B.active → ¬ p.Bad B gentle) :
    p.Contact B R c := by
  by_cases hi : i ∈ B.active
  · exact (contact_of_not_bad h (hb hi)).mono le
  obtain ⟨t,ht,hm⟩ := hc
  refine ⟨t,ht,hm.mono_active fun j hj => ?_⟩
  obtain ⟨hj,ha⟩ := Finset.mem_inter.mp hj
  exact (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hi ha)

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Probe
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}

namespace Move

/-- Nonincrease through level n at a center, if the new testing ideal
contracts into the old one. -/
lemma order_le_center (s : Move P Q) (h : Flag H C) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n)
    {C' : Ideal Q.A} (h' : Flag (s.strict H) C')
    (href : C'.comap s.φ ≤ C)
    (ho : s.ctrl H n I ≤ fil (s.strict H) C' (n+1)) :
    I ≤ fil H C (n+1) := by
  rw [h.detect_order]
  apply le_trans _ href
  apply Ideal.map_le_iff_le_comap.mp
  exact s.map_le_ctrl.trans
    ((s.ctrl_jets_le h.left le hi le_rfl).trans (h'.detect_order.mp ho))

lemma Watch.exceptional (w : s.Watch H C) (ne : C ≠ ⊤) (e : C = H ⊔ T) :
    T.map s.φ = s.E := by
  have eq : s.C = H ⊔ T := w.center.trans e
  have ht : T ≤ s.C := le_sup_right.trans eq.ge
  have st : s.strict T = ⊤ := by
    by_contra hn
    apply sup_proper (w.strict_proper ne) hn
    rw [← s.strict_sup (le_sup_left.trans eq.ge) ht, ← eq, s.strict_center]
  rw [s.map_eq ht, st, Ideal.mul_top]

lemma Watch.recover (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T) :
    (s.strict H ⊔ s.E^n).comap s.φ ≤ H ⊔ T^n := by
  obtain ⟨a, rfl⟩ := t.exists_generator
  have le : H ≤ s.C := le_sup_left.trans (w.center.trans e).ge
  have eg : van (s.φ a) = s.E := (map_van ..).symm.trans (w.exceptional ne e)
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, sup_top_eq, sup_top_eq]; exact le_top
  | succ n ih =>
    intro f hf
    have h0 : f ∈ H ⊔ van a := e.le (w.reflects ((Ideal.comap_mono
      (sup_le_sup le_rfl (Ideal.pow_le_self (Nat.succ_ne_zero _)))) hf))
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h0
    obtain ⟨y,rfl⟩ := mem_van_iff.mp hy
    have hfx : s.φ x ∈ s.strict H := s.map_le_strict (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_comap, map_add, map_mul,
      Ideal.add_mem_iff_right _ (Submodule.mem_sup_left hfx), pow_succ',
      (s.cuts_strict h le).mul_mem_iff eg, ← Ideal.mem_comap] at hf
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp (ih hf)
    rw [mul_add, ← add_assoc, pow_succ']
    exact Ideal.add_mem _ (Submodule.mem_sup_left (H.add_mem hx (H.mul_mem_left _ hz)))
      (Submodule.mem_sup_right (Ideal.mul_mem_mul (mem_van _) hb))

/-- At this observation point, the order along C drops by
the marking. -/
lemma Watch.drop (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T)
    {m : ℕ} (hi : I ≤ fil H C m) (r : ℕ) :
    s.ctrl H m I ≤ fil (s.strict H) (s.strict H ⊔ s.E) r ↔
    I ≤ fil H C (m+r) := by
  have hi' : I ≤ fil H s.C m := by rwa [w.center]
  have carries := (s.carries_ctrl hi').same
  have cut := (s.cuts_strict h (le_sup_left.trans (w.center.trans e).ge)).pow m
  rw [fil_sup]
  constructor
  · intro hq
    rw [e, fil_sup]
    apply le_trans _ (w.recover h ne t e)
    apply Ideal.map_le_iff_le_comap.mp
    rw [carries.le_iff le_sup_left]
    refine (Ideal.mul_mono le_rfl hq).trans ?_
    rw [pow_add, Ideal.mul_sup]
    exact sup_le_sup Ideal.mul_le_right le_rfl
  · intro ho
    apply cut.cancel_le
    rw [← carries.le_iff le_sup_left, ← pow_add]
    apply (Ideal.map_mono ho).trans
    rw [← w.center, fil, Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup s.map_le_strict le_rfl

end Move

namespace Similar

variable {B : Border P} {F : Finset ℕ} {i : ℕ} {m : ℕ+} {p q : Problem P m}

/-- Reading orders in units of the marking by blowing up
repeatedly along a wall. -/
lemma peel (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i) (ne : C ≠ ⊤)
    (r : ℕ) (ho : p.I ≤ fil p.H C ((r+1) * (m : ℕ))) :
    C = q.H ⊔ B.wall i ∧ q.I ≤ fil q.H C ((r+1) * (m : ℕ)) := by
  induction r generalizing P i with
  | zero =>
    rw [zero_add, one_mul] at ho ⊢
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne ⟨le_sup_left.trans eq.ge, ho⟩
    exact ⟨e, b.order⟩
  | succ r ih =>
    rw [add_mul, one_mul, add_comm _ (m : ℕ)] at ho ⊢
    have a : p.Accept C :=
      ⟨le_sup_left.trans eq.ge, ho.trans (fil_anti (Nat.le_add_right ..))⟩
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne a
    have old := B.old (proper_of_le (le_sup_right.trans eq.ge) ne)
    have wf : Fits B (insert i F) C (c+1) := eq ▸ hp.wall old hi
    obtain ⟨Q,s,w⟩ := probes.watch (B.clean_wall i) eq hp.neat (hp.meets.cuts hi) wf.neat ne
    have center : B.Center (insert i F) s.C := ⟨_, w.center ▸ wf⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have a' := w.center.symm ▸ a
    have b' := w.center.symm ▸ b
    have fresh : B.n ∉ F := fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn))
    obtain ⟨e', hq'⟩ := ih (sim.turn x a')
      (Problem.fit_turn hp x a') (Problem.fit_turn hq x b')
      fresh (by rw [x.new]; rfl) (w.proper ne)
      ((w.drop hp.neat ne (B.clean_wall i) eq a.order _).mpr ho)
    -- Thus the very same observation point works to read q.
    rw [x.new] at e'
    change _ = s.strict q.H ⊔ s.E at e'
    have wq : s.Watch q.H C := ⟨w.center, by rw [← e']; exact w.reflects⟩
    rw [e'] at hq'
    exact ⟨e, (wq.drop hq.neat ne (B.clean_wall i) e b.order _).mp hq'⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Axis
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis


namespace Along

lemma next (a : Along p L T I d n) (h : Neat p.H) (le : L ≤ s.C)
    (e : T.map s.φ = s.E) :
    Along (p.turn s) (s.strict L) s.E (s.ctrl p.H ((m:ℕ)+d) I) d (n+1) := by
  have lc := a.le.trans le
  refine ⟨s.strict_mono a.le, ?_, s.ctrl_le_fil h lc le a.order⟩
  let I' := s.ctrl p.H ((m:ℕ)+d) I
  change Same (s.strict p.H) (s.ctrl p.H m p.I) (s.E ^ ((n+1)*d) * I')
  have ct : s.Carries p.H 0 (T ^ (n*d)) (s.E ^ (n*d)) := by
    simpa only [Ideal.map_pow, e] using
      (s.carries_map (H := p.H) (I := T ^ (n*d)))
  have ci : s.Carries p.H m I (s.E ^ d * I') := by
    simpa only [Nat.add_sub_cancel_left] using
      (s.carries_ctrl (a.order.trans (fil_mono le_rfl le))).drop (Nat.le_add_right ..)
  have cm := (ct.mul ci).change a.factor.symm Same.refl
  rw [zero_add, ← mul_assoc, ← pow_add, ← Nat.succ_mul] at cm
  rw [cm.ctrl_eq h lc]
  exact Same.add_left.symm

end Along

lemma terminal (probes : Probes k) (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hc : Neat (L ⊔ T)) (ne : L ⊔ T ≠ ⊤)
    (wall : ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  obtain ⟨i, hi, rfl⟩ := wall
  obtain ⟨r, er⟩ : ∃ r, n*(d+1) = (r+1) * (m:ℕ) :=
    ⟨((m:ℕ)+d+1)*d + ((m:ℕ)+d), by rw [count]; ring⟩
  have le := sup_le_sup a.le (le_refl (B.wall i))
  have ho := a.wall
  rw [er] at ho
  have hpq := (sim.peel probes hp hq hi rfl (proper_of_le le ne) r ho).2
  rw [← er, mul_add, mul_one] at hpq
  have ho' := hpq.trans (fil_mono le_rfl le)
  have lc : q.H ≤ L ⊔ B.wall i := b.le.trans le_sup_left
  have hz : Flag q.H (L ⊔ B.wall i) := ⟨hq.neat, hc, lc⟩
  have g := (hq.meets.grade hi lc ne le_sup_right).pow hz (n*d)
  rw [mul_one] at g
  rw [b.factor.fil_iff, g.mul_le_iff hz, Nat.add_sub_cancel_left] at ho'
  refine ho'.trans (fil_anti ?_)
  nth_rw 1 [count]
  exact Nat.le_mul_of_pos_right _ m.pos

lemma iterate (probes : Probes k) (N : ℕ)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hl : Fits B S L l) (ht : Clean T 1)
    {A : Finset ℕ} (hc : Fits B A (L ⊔ T) (l+1))
    (ne : L ⊔ T ≠ ⊤)
    (wall : 0 < n → ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n + N = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  induction N generalizing P n A with
  | zero =>
    rw [add_zero] at count
    exact terminal probes sim hp hq hc.neat ne
      (wall (by rw [count]; exact Nat.mul_pos (Nat.succ_pos _) m.pos)) a b count
  | succ N ih =>
    obtain ⟨Q, s, w⟩ := probes.watch ht rfl hl.neat
      (hl.clean.cuts ht hc.clean) hc.neat ne
    have center : B.Center A s.C := ⟨_, w.center ▸ hc⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have le : L ≤ s.C := le_sup_left.trans w.center.ge
    have ex := w.exceptional ne rfl
    have ap := a.accept.mono le
    have bq := b.accept.mono le
    have hl' := x.fits hl le
    have hq' := Problem.fit_turn hq x bq
    have hc' : Fits B' (insert B.n S) (s.strict L ⊔ s.E) (l+1) := by
      rw [← x.new]
      exact hl'.wall (B'.mem_labels.mpr (by rw [x.next]; exact Nat.lt_succ_self _))
        (fun hn => lt_irrefl _ (B.mem_labels.mp (hl.labels hn)))
    have result := ih (sim.turn x ap)
      (Problem.fit_turn hp x ap) hq' hl' s.clean_E hc' (w.proper ne)
      (fun _ => ⟨B.n, fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn)), x.new.symm⟩)
      (a.next hp.neat le ex) (b.next hq.neat le ex) (by omega)
    exact s.order_le_center ⟨hq.neat, hc.neat, b.le.trans le_sup_left⟩ bq.le
      (b.order.trans (fil_mono le_rfl le))
      ⟨hq'.neat, hc'.neat, (s.strict_mono b.le).trans le_sup_left⟩ w.reflects result

variable {U : Ideal Q.A}

lemma fits_line (line : s.Line U) (x : Cross B B' s ∅)
    (hc : Fits B S C l) :
    Fits B' S (s.strict C ⊔ U) (l+1) := by
  have h := x.fits hc (by rw [line.passive]; exact le_top)
  refine ⟨h.labels, h.le.trans le_sup_left, fun T hd => ?_⟩
  have eq : B'.zone T = (B.zone T).map s.φ := by
    simp only [Border.zone, Finset.sup_eq_iSup, Ideal.map_iSup, x.map_passive line.passive]
  rw [sup_right_comm, eq, s.strict_passive line.passive,
    ← Ideal.map_sup, Nat.add_right_comm l 1]
  exact line.clean (hc.meets T hd)

lemma step (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (ne : C ≠ ⊤)
    (ple : p.H ≤ C) (qle : q.H ≤ C)
    (hp' : p.I ≤ fil p.H C ((m:ℕ)+d+1))
    (hq' : q.I ≤ fil q.H C ((m:ℕ)+d)) :
    q.I ≤ fil q.H C ((m:ℕ)+d+1) := by
  obtain ⟨l,hc⟩ := center
  obtain ⟨Q,s,U,line⟩ := probes.line P
  have ctr : B.Center ∅ s.C := line.passive ▸ Border.center_top (Finset.empty_subset _)
  obtain ⟨B', x⟩ := ctr.exists_cross
  have le : C ≤ s.C := line.passive ▸ le_top
  have ap : p.Accept s.C := line.passive ▸ p.accepts_top
  have bq : q.Accept s.C := line.passive ▸ q.accepts_top
  have hc' := fits_line line x hc
  have hq'' := Problem.fit_turn hq x bq
  have ht : Clean U 1 := by
    simpa only [Ideal.map_bot, bot_sup_eq] using line.clean clean_bot
  have ref : (s.strict C ⊔ U).comap s.φ ≤ C := by
    rw [s.strict_passive line.passive]; exact line.reflects C
  have result := iterate (d := d) probes _ (sim.turn x ap)
    (Problem.fit_turn hp x ap) hq'' (x.fits hc le) ht hc' (proper_of_reflects _ ref ne)
    (fun hn => ((Nat.lt_irrefl _) hn).elim)
    (along_line line ple (by rwa [← add_assoc]))
    (along_line line qle hq') (zero_add _)
  exact s.order_le_center ⟨hq.neat,hc.neat,qle⟩ bq.le
    (hq'.trans (fil_mono le_rfl le))
    ⟨hq''.neat,hc'.neat,(s.strict_mono qle).trans le_sup_left⟩ ref result

end Axis

lemma Similar.order_of_probes (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C)
    (ho : p.I ≤ fil p.H C n) :
    q.I ≤ fil q.H C n := by
  by_cases ne : C = ⊤
  · rw [ne, fil_top_right]; exact le_top
  have b := (sim.accept center).mp a
  rcases le_total n (m:ℕ) with h|h
  · exact b.order.trans (fil_anti h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact b.order
  | succ d ih =>
    exact Axis.step probes sim hp hq center ne a.le b.le ho
      (ih (ho.trans (fil_anti (Nat.le_succ _))))

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blowup moves

Produce moves from geometric blowups, at any point over
a smooth point where the center is neat.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData AffineSpace

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {p : Y ⟶ X}
  {I : X.IdealSheafData} {y : Y}

omit [CharZero k] in
lemma substitution (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    {ι κ : Type} [Finite ι] [Finite κ] {z : ι → X.Os (p y)} {w : κ → X.Os (p y)}
    (hc : π.Coord (p y) (Sum.elim z w)) (hi : gen z = I.stalk (p y)) :
    ∃ (i : ι) (v : ι → Y.Os y),
      (p ≫ π).Coord y (Sum.elim v (p.mapOs y ∘ w)) ∧
      van (v i) = (I.stalk (p y)).map (p.mapOs y) ∧
      p.mapOs y (z i) = v i ∧
      ∀ j, j ≠ i → p.mapOs y (z j) = v i * v j := by
  let S : Set (ι ⊕ κ) := Set.range Sum.inl
  have eq : Set.range (fun i : S => Sum.elim z w i.val) = Set.range z := by
    change Set.range (Sum.elim z w ∘ (Subtype.val : S → _)) = _
    rw [Set.range_comp, Subtype.range_val]
    exact (Set.range_comp (Sum.elim z w) Sum.inl).symm
  obtain ⟨_, ⟨i, rfl⟩, u, e, hu, ee⟩ := b.exists_coord y fg hc
    (C := S) (by rw [eq, ← hi]; rfl)
  rw [stalk_comap] at ee
  refine ⟨i, u ∘ Sum.inl, ?_, ee.symm, ?_, fun j hj => ?_⟩
  · convert hu using 1
    all_goals try with_reducible_and_instances rfl
    ext (j | j)
    · rfl
    simpa [blowCoords, S] using congrFun e.symm (.inr j)
  · simpa [blowCoords_self] using congrFun e.symm (.inl i)
  · simpa [blowCoords, S, hj] using congrFun e.symm (.inl j)

lemma passive_smooth (b : I.IsBlowup p) (e : I.stalk (p y) = ⊤) : p.SmoothAt y :=
  (b.etaleAt (by rwa [mem_support_iff_stalk_ne_top, not_ne_iff])).smoothAt

lemma blow_smooth (hx : π.SmoothAt (p y))
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) : (p ≫ π).SmoothAt y := by
  by_cases e : I.stalk (p y) = ⊤
  · exact (passive_smooth b e).comp hx
  obtain ⟨_, hc⟩ := hc
  obtain ⟨z, hz, eq⟩ := hc e
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨_, _, hy, _⟩ := substitution b fg (π := π) hw.coord eq
  exact hy.smoothAt

def blowMove {π' : Y ⟶ Sp k}
    (hx : π.SmoothAt (p y)) (hy : π'.SmoothAt y) (e : p ≫ π = π')
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) :
    Move (site hx) (site hy) where
  C := I.stalk (p y)
  φ := p.mapOs y
  neat := hc
  scalar := by subst π'; exact site_scalar ..
  passive h _ _ _ hz := by subst π'; exact Hom.Coord.precomp hz (passive_smooth b h)
  isLocal _ := inferInstanceAs (IsLocalHom (p.mapOs y))
  changeCoord _ _ _ _ _ _ _ hz := by subst π'; exact substitution b fg hz

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Order
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order detected by similarity

Complete the Hironaka trick by providing the probes for
places of schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {f : Y ⟶ X}
  {x : X} {y : Y} {P : Place k}

lemma move_reflects {Q : Place k} (s : Move P Q)
    {H : Ideal P.A} (le : H ≤ s.C)
    (pc : PrincipalCartier (s.C.map (Ideal.Quotient.mk H)))
    (g : Q.A →+* P.A ⧸ H) (e : g.comp s.φ = Ideal.Quotient.mk H) :
    (s.strict H ⊔ s.E).comap s.φ ≤ s.C := by
  have ee : s.E.map g = s.C.map (Ideal.Quotient.mk H) := by
    rw [Move.E, Ideal.map_map, e]
  have eh : (s.strict H).map g = ⊥ := by
    apply (cuts_bot pc).cancel_eq
    rw [← ee, ← Ideal.map_mul, ← s.map_eq le, Ideal.map_map, e, Ideal.map_quotient_self]
    simp
  refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
  rw [Ideal.map_sup, ee, eh, bot_sup_eq, Ideal.comap_comap, e, Ideal.comap_map_mk le]

lemma exists_lift {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q] {I : X.IdealSheafData} (b : I.IsBlowup f)
    (pc : PrincipalCartier ((I.stalk x).map q)) :
    ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* R), g.comp (f.mapOs' _ _ h) = q := by
  have : (I.comap ((X.ptOs x).map q).hom).IsCartier := by
    rw [← ideal_eval, eval_map, eval_ptOs]
    exact Sp.isCartier_ideal _ pc
  let a : Y.pt R := ⟨b.lift _ this⟩
  obtain ⟨h,e⟩ := support_retract q a (f := f) (pt.ext (b.lift_fac _ this))
  exact ⟨_,h,_,e⟩

lemma watch (hx : π.SmoothAt x) (H C : Ideal (X.Os x)) (le : H ≤ C)
    (hc : Neat (P := site hx) C) (ne : C ≠ ⊤)
    (pc : PrincipalCartier (C.map (Ideal.Quotient.mk H))) :
    ∃ Q, ∃ s : Move (site hx) Q, s.Watch H C := by
  obtain ⟨I, eq⟩ := extend_ideal (P := site hx) C
  change X.IdealSheafData at I
  change I.stalk x = C at eq
  subst C
  obtain ⟨Y,f,b⟩ := I.exists_isBlowup
  obtain ⟨y,e,g,w⟩ : ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* X.Os x ⧸ H),
      g.comp (f.mapOs' _ _ h) = Ideal.Quotient.mk H := by
    have : Nontrivial (X.Os x ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le le ne)
    have : IsLocalRing (X.Os x ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact exists_lift _ b pc
  subst x
  have fg := fg_here hx I
  have hy := blow_smooth hx b fg hc
  let s := blowMove hx hy rfl b fg hc
  exact ⟨_,s,rfl,move_reflects s le pc g w⟩

lemma has_probes : Probes k where
  line P := line P.smooth
  watch {P H C T} _ e _ cut hc ne := by
    subst C
    exact watch P.smooth H _ le_sup_left hc ne (principal cut)

/-- Orders along accepted centers are intrinsic under similarity. -/
lemma Similar.order_iff {B : Border P} {C : Ideal P.A} {F S : Finset ℕ}
    {c : ℕ} {m : ℕ+} {p q : Problem P m}
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ q.I ≤ fil q.H C n :=
  ⟨sim.order_of_probes has_probes hp hq center a,
    sim.symm.order_of_probes has_probes hq hp center ((sim.accept center).mp a)⟩

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Companion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

lemma accept_companion (h : Neat p.H) (hc : Neat C) :
    (p.companion B w r).Accept C ↔
      p.Accept C ∧ p.residual B w ≤ fil p.H C r := by
  constructor
  · intro a
    have le : p.H ≤ C := a.le
    have flag : Flag p.H C := ⟨h,hc,le⟩
    have e : p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ) ≤ fil p.H C ((m:ℕ)*r) :=
      le_sup_right.trans a.order
    refine ⟨⟨le,(flag.pow_le_iff r.pos).mp ?_⟩,
      (flag.pow_le_iff m.pos).mp (le_sup_right.trans e)⟩
    rw [mul_comm]
    exact le_sup_left.trans e
  · rintro ⟨a,j⟩
    refine ⟨a.le,sup_le le_fil (sup_le ?_ (power_le_fil j m))⟩
    rw [PNat.mul_coe, Nat.mul_comm]
    exact power_le_fil a.order r

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma simple_companion : (p.companion B w r).Simple := by
  refine simple_iff.mpr fun a => ⟨a.order, fun lt => ?_⟩
  obtain ⟨hit,j⟩ := (accept_companion h.neat P.neat_m).mp a
  have g : Grade p.H P.m r (p.residual B w) := ⟨j,h.low hit⟩
  exact (g.pow (hit.flag h.neat P.neat_m) m).not_le
    (le_sup_right.trans (le_sup_right.trans lt))

lemma turn_of_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  exact h.turn x a j

lemma turn_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.companion B w r).turn s =
      (p.turn s).companion B' (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  have carries : s.Carries p.H ((m:ℕ)*r)
      (p.companion B w r).I
      ((p.turn s).I ^ (r:ℕ) ⊔ (p.turn s).residual B' (reweight w B.n S m r) ^ (m:ℕ)) := by
    rw [h.residual_turn x a j (h.weight_add a x.center)]
    have := (s.carries_ctrl a.order).pow r
    rw [Nat.mul_comm] at this
    exact (this.sup ((s.carries_ctrl j).pow m)).change Same.add_left (by rfl)
  exact Problem.ext rfl (carries.ctrl_eq h.neat a.le)

lemma companion_iff {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) (hc : B.Center S C) :
    (p.companion B w r).Accept C ↔ (q.companion B w r).Accept C := by
  rw [accept_companion h.neat hc.neat, accept_companion h'.neat hc.neat,
    ← sim.accept hc]
  apply and_congr_right
  intro a
  rw [h.residual_order hc a.le,
    h'.residual_order hc ((sim.accept hc).mp a).le,
    sim.order_iff h.fit h'.fit hc a]

lemma similar_companion {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) :
    Similar B (p.companion B w r) (q.companion B w r) := by
  refine Similar.coinduct (fun {P} B p' q' => ∃ (p q : Problem P m) (w : ℕ → ℕ),
    p' = p.companion B w r ∧ q' = q.companion B w r ∧
    p.Bound B F c w r ∧ q.Bound B F c w r ∧ Similar B p q)
    ⟨_,_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩
    exact fun _ _ => h.companion_iff h' sim
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩ _ _ s _ x a
    have b := (h.companion_iff h' sim x.center).mp a
    exact ⟨_,_,_,h.turn_companion x a,h'.turn_companion x b,
      h.turn_of_companion x a,h'.turn_of_companion x b,
      sim.turn x ((accept_companion h.neat s.neat).mp a).1⟩

lemma pure_companion {W : Ideal P.A} (hp : p.Pure W)
    (hb : B.Bare) (hit : (p.companion B w r).Hit) :
    (p.companion B w r).Pure W := by
  obtain ⟨a,j⟩ := (accept_companion h.neat P.neat_m).mp hit
  have g : Grade p.H P.m r p.I := by
    rw [← residual_eq (w := w) hb.mon_top]
    exact ⟨j,h.low a⟩
  have ne : p.H ≠ W := by
    intro eq
    apply g.not_le_left
    rw [eq]
    exact hp.accept.sub
  have e : r = m := Subtype.ext (g.unique (hp.grade h.neat ne a P.neat_m P.proper))
  subst r
  have acc := (accept_companion (B := B) (w := w) (r := m) h.neat hp.neat).mpr
    ⟨hp.accept, by rw [residual_eq hb.mon_top]; exact hp.eq.le⟩
  refine ⟨hp.neat, hp.le, le_antisymm acc.order (sup_le (p.companion B w m).le ?_)⟩
  rw [PNat.mul_coe, pow_mul]
  exact (Ideal.pow_right_mono (pow_le_fil.trans hp.eq.ge) m).trans
    (le_sup_left.trans le_sup_right)

lemma permit_of_companion (hr : gentle → 2 ≤ (r:ℕ))
    (hc : Neat C) (ok : (p.companion B w r).Permitted B False C) :
    p.Permitted B gentle C := by
  obtain ⟨a,j⟩ := (accept_companion h.neat hc).mp ok.accept
  refine ⟨a, fun hb ne W hp =>
    ok.shield hb ne W (h.pure_companion hp hb (ok.accept.hit ne)),
    fun ne => ⟨a.hit ne, fun hg => ?_⟩⟩
  exact (le_residual.trans j).trans ((fil_anti (hr hg)).trans
    (fil_mono le_sup_left (le_m ne)))

lemma lower {a : ℕ} (ha : a+1 = (r:ℕ))
    (done : ¬ (p.companion B w r).Bad B False) :
    p.Bound B F c w a :=
  { h with
    low := fun hit g => done
      ⟨(accept_companion h.neat P.neat_m).mpr ⟨hit,by rwa [ha] at g⟩, False.elim⟩ }

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

variable {X}

variable {Z : Scheme.{0}} {f : Z ⟶ X.X} {π : Z ⟶ Sp k}

def Center.move (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) :
    Move (X.place (f z)) (site (π.smoothAt z)) :=
  blowMove _ _ e b (C.fg.fgAt _) (h (f z)).neat

lemma Center.wall (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) (i : ℕ) :
    (X.newWall A C f i).stalk z =
      (X.border (f z)).after (h.move b e z) A i := by
  rw [newWall, Border.after, show (X.border _).n = X.n from rfl]
  split
  · exact stalk_comap ..
  split
  · rw [stalk_quotBy _ b.isCartier.fg, stalk_comap, stalk_comap]
    rfl
  · exact stalk_comap ..

end Scene

structure Step (X Y : Scene k) where
  C : X.X.IdealSheafData
  A : Finset ℕ
  center : X.Center A C
  f : Y.X ⟶ X.X
  «over» : f ≫ X.π = Y.π
  blow : C.IsBlowup f
  next : Y.n = X.n + 1
  walls : Y.wall = X.newWall A C f

lemma Scene.Center.step (h : X.Center A C) :
    ∃ Y, ∃ s : Step X Y, s.A = A ∧ s.C = C := by
  obtain ⟨Z,f,b⟩ := C.exists_isBlowup
  have := b.smooth h.smoothIdeal
  have := b.proper C.fg
  let move := h.move b rfl
  have wall (z : Z) : (fun i => ((X.newWall A C f i).stalk z :
      Ideal (site ((f ≫ X.π).smoothAt z)).A)) =
      (X.border (f z)).after (move z) A := funext (h.wall b rfl z)
  let Y : Scene k := {
    X := Z, π := f ≫ X.π
    compact := QuasiCompact.compactSpace_of_compactSpace f
    n := X.n + 1, wall := X.newWall A C f
    past := fun z i hi => (h.wall b rfl z i).trans (Border.after_past _ _ _ _ hi)
    clean := fun z T => by
      rw [wall]
      exact Border.after_clean (h (f z)) T }
  exact ⟨Y, ⟨C,A,h,f,rfl,b,rfl,rfl⟩, rfl,rfl⟩

lemma Scene.exists_dim (X : Scene k) : ∃ d, X.DimLE d :=
  let ⟨d,h⟩ := X.π.isLocallyConstant_rdim.range_finite.bddAbove
  ⟨d,fun x => h (Set.mem_range_self x)⟩

namespace Step

variable (s : Step X Y)

def move (y : Y.X) : Move (X.place (s.f y)) (Y.place y) :=
  s.center.move s.blow s.over y

lemma cross (y : Y.X) :
    Cross (X.border (s.f y)) (Y.border y) (s.move y) s.A :=
  ⟨s.center (s.f y), s.next,
    funext fun i => (congrArg (fun W : ℕ → Y.X.IdealSheafData => (W i).stalk y)
      s.walls).trans (s.center.wall s.blow s.over y i)⟩

include s

lemma labels : X.labels ⊆ Y.labels := by
  rw [Scene.labels, Scene.labels, s.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma dim {d : ℕ} (h : X.DimLE d) : Y.DimLE d := by
  intro y
  change Y.π.rdim y ≤ d
  rw [← s.over, s.blow.rdim s.center.smoothIdeal y (X.π.smoothAt _)]
  exact h (s.f y)

end Step

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Spread
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading ideal families

Ideal families occurring in coherent problems are locally generated
by finite systems of functions. We prove preservation by jets,
and openness of cleanness and of meeting a border.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}

namespace Spread

variable {I J H : Ideals X} {t : Terms X}
  {ι κ : Type} {c : ℕ}

lemma sup (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y ⊔ J y) :=
  h.fgAt.sup h'

lemma quot (h : Spread x I) (h' : Spread x J) : Spread x (fun y => (I y).quotBy (J y)) :=
  h.fgAt.quotBy h'

lemma pull (s : Step X Y) (y : Y.X) (h : Spread (s.f y) I) :
    Spread y (fun z => (I (s.f z)).map (s.move z).φ) :=
  h.fgAt.comap s.f y

lemma finite_sup (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => s.sup (fun i => L i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact bot
  | insert i s _ ih => simp only [Finset.sup_insert]; exact (h i).sup ih

lemma zone (T : Finset ℕ) : Spread x (fun y => (X.border y).zone T) :=
  finite_sup T _ wall

lemma meets {F : Finset ℕ} (h : Spread x H) (hm : Meets (X.border x) F (H x) c) :
    ∀ᶠ y in 𝓝 x, Meets (X.border y) F (H y) c := by
  have he (T : X.labels.powerset) :
      ∀ᶠ y in 𝓝 x, Disjoint F T.val →
        Clean (H y ⊔ (X.border y).zone T) (c + T.val.card) := by
    by_cases hd : Disjoint F T.val
    · exact ((h.sup (zone T)).clean (hm T hd)).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ hd' => (hd hd').elim
  filter_upwards [eventually_all.mpr he] with y hy
  exact meets_iff.mpr fun T ht =>
    hy ⟨T,Finset.mem_powerset.mpr (ht.trans (X.border y).active_subset)⟩

/-! ## Jets -/

lemma deriv_raw (z : ι → Terms X)
    (hz : (X.place x).Chart (fun j => z j x)) (i : ι) (t : Terms X) :
    (X.place x).scalar.partDeriv (fun j => z j x) i (t x) = X.π.derivRaw z i t x := by
  erw [Hom.derivRaw_apply]
  exact ((Place.chart_iff.mp hz).partDeriv_map
    ((Sp k).ptOs (X.π x)).toRingHom (RingHom.id (X.place x).A)
    (g := X.π.mapOs x) (X.place x).scalar_eq (Hom.Chart.formal hz) i (t x)).symm

lemma deriv_spread [Fintype ι] [Fintype κ]
    (h : Spread x H) (hi : Spread x I) (le : H x ≤ I x)
    {v : ι ⊕ κ → (X.place x).A} (hv : (X.place x).Chart v)
    (e : H x = gen (v ∘ Sum.inl)) :
    Spread x (fun y => D (H y) (I y)) := by
  obtain ⟨z,hz,rfl⟩ := extend_terms v
  have hc : ∀ᶠ y in 𝓝 x, (X.place y).Chart (fun i => z i y) :=
    Hom.Chart.eventually z hv hz
  have eh := h.eventually_eq (span (z ∘ Sum.inl) (fun i => hz (.inl i))) e
  obtain ⟨n,g,hg,eg⟩ := hi.fgAt.exists_span
  change Fin n → Terms X at g
  change ∀ᶠ y in 𝓝 x, I y = gen (fun i => g i y) at eg
  let t (i : κ × Fin n) : Terms X := X.π.derivRaw z (.inr i.1) (g i.2)
  have ht (i) : X.X.RegAt x (t i) :=
    Hom.Chart.regAt_derivRaw z hv hz (hg i.2) _
  refine (hi.sup (span t ht)).congr ?_
  filter_upwards [hc, eh, eg, h.eventually_le hi le] with y hy eh' eg' le'
  change H y = gen ((fun i => z i y) ∘ Sum.inl) at eh'
  rw [eh', eg'] at le' ⊢
  rw [chart_deriv hy _ le']
  exact congrArg (_ ⊔ ·) (congrArg gen (funext fun i => (deriv_raw z hy _ (g i.2)).symm))

lemma derivs (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I) (le : H x ≤ I x) :
    Spread x (fun y => D (H y) (I y)) := by
  by_cases ne : H x = ⊤
  · apply top.congr
    filter_upwards [hi.eventually_eq top (top_unique (ne.ge.trans le))] with y e
    exact (top_unique (e.ge.trans le_D)).symm
  obtain ⟨_,hn⟩ := hn
  obtain ⟨z,hz,e⟩ := hn ne
  obtain ⟨t,ht⟩ := hz.exists_chart
  exact deriv_spread h hi le ht e.symm

lemma jet (h : Spread x H) (hn : Neat (H x)) (hi : Spread x I)
    (le : H x ≤ I x) (n : ℕ) :
    Spread x (fun y => jets (H y) n (I y)) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    simp only [jets_succ]
    exact h.derivs hn ih (le.trans le_jets)

end Spread

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Family
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of similar problems

On each scene we work with a family, a collection of local problems
at each point. For validity we require similarity, and only a mild
coherence condition: at every point, some problem of the family
extends in a neighborhood. This makes it easy to enlarge families
when passing to auxiliary problems.

Similarity will ensure the centers we choose only depend on the
family and not on the particular local member used to construct them.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable (L : Family X m)

def after (s : Step X Y) : Family Y m where
  has y p' := ∃ p, L.has (s.f y) p ∧ p.turn (s.move y) = p'

def Allows (gentle : Prop) (s : Step X Y) : Prop :=
  ∀ x p, L.has x p → p.Permitted (X.border x) gentle (s.C.stalk x)

/-- A finite sequence of allowed steps ending in a good family exists. -/
inductive Solved (gentle : Prop) : {X : Scene k} → Family X m → Prop
  | finish {X : Scene k} {L : Family X m} (h : L.Done gentle) : Solved gentle L
  | step {X Y : Scene k} {L : Family X m} (s : Step X Y)
      (ok : L.Allows gentle s) (rest : Solved gentle (L.after s)) : Solved gentle L

variable {L}

lemma Allows.accept {s : Step X Y} (ok : L.Allows gentle s) {y : Y.X} {p}
    (hp : L.has (s.f y) p) : p.Accept (s.move y).C :=
  (ok _ p hp).accept

lemma Valid.after (v : L.Valid F c) {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Valid F c where
  labels := v.labels.trans s.labels
  fit := by
    rintro y _ ⟨p,hp,rfl⟩
    exact Problem.fit_turn (v.fit hp) (s.cross y) (ok.accept hp)
  similar := by
    rintro y _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (v.similar hp hq).turn (s.cross y) (ok.accept hp)
  localize y := by
    obtain ⟨p,hp,h⟩ := v.localize (s.f y)
    have he : Spread y (fun z => (s.move z).E) :=
      Spread.pull s y (Spread.stalk s.C)
    have hh : Spread y (fun z => (s.move z).strict (p (s.f z)).H) :=
      (Spread.pull s y h.space).quot he
    refine ⟨fun z => (p (s.f z)).turn (s.move z), ?_,
      hh, (hh.sup (Spread.pull s y h.ideal)).quot (he.pow m)⟩
    exact ((s.f.continuous.tendsto y).eventually hp).mono fun z hz => ⟨_,hz,rfl⟩

/-- Glue local center ideals defined using any member of the family. -/
lemma Valid.step (v : L.Valid F c)
    (J : ∀ x, Problem (X.place x) m → Ideal (X.place x).A) (A : Finset ℕ)
    (intrinsic : ∀ x p q, L.has x p → L.has x q → J x p = J x q)
    (spread : ∀ x (p : Sys X m), L.has x (p x) → RegularSys x p →
      Spread x (fun y => J y (p y)))
    (perm : ∀ x p, L.has x p → (X.border x).Center A (J x p) ∧
      p.Permitted (X.border x) gentle (J x p)) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = A ∧
      ∀ y p, L.has (s.f y) p → J (s.f y) p = (s.move y).C := by
  choose p hp using v.member
  have h (x) : QCAt x (fun y => J y (p y)) := by
    obtain ⟨q,hq,hr⟩ := v.localize x
    exact ((spread x q hq.here hr).congr
      (Eventually.mono hq fun y hy => intrinsic y _ _ hy (hp y))).fgAt.qcAt
  have hc : X.Center A (ofStalk _ h) := by
    intro x
    erw [stalk_ofStalk]
    exact (perm x _ (hp x)).1
  obtain ⟨Y,s,a,c⟩ := hc.step
  have e (x q) (hq : L.has x q) : J x q = s.C.stalk x := by
    erw [c, stalk_ofStalk]; exact intrinsic x _ _ hq (hp x)
  exact ⟨Y,s,fun x q hq => e x q hq ▸ (perm x q hq).2, a, fun y => e _⟩

/-- The induction hypothesis for solving problems: d bounds
dimension and c is the subspace codimension. -/
def Goal (k : Type) [Field k] [CharZero k] (d c : ℕ) : Prop :=
  ∀ {X : Scene k} {m : ℕ+} {F : Finset ℕ} {L : Family X m} {gentle : Prop},
    X.DimLE d → L.Valid F c → (gentle → m = 1) → L.Solved gentle

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

lemma combined_le_fil {H : Ideal P.A} (h : Flag H C) :
    combined m K ≤ fil H C (big m) ↔ ∀ j < (m:ℕ), K j ≤ fil H C ((m:ℕ)-j) := by
  simp only [combined, Finset.sup_le_iff, Finset.mem_range]
  exact forall₂_congr fun j hj => by rw [← copies_mul hj, h.pow_le_iff (copies_pos hj)]

lemma expands_coeff (h : Clean p.H c)
    (ht : t ∈ p.topJet) (hc : Clean (p.H ⊔ van t) (c+1)) :
    p.Expands (p.coeff (van t)) := by
  refine ⟨⟨h.neat,hc.neat,t,ht,rfl,fun j => jets p.H j p.I,rfl,rfl,fun j _ => le_rfl,?_⟩⟩
  intro ne
  obtain ⟨δ,hl,u⟩ := h.diff_section hc ne
  refine ⟨δ,hl,u.symm ▸ isUnit_one,fun j _ => ⟨le_sup_left, fun _ hx => ?_⟩⟩
  exact Submodule.mem_sup_right (by rw [jets_succ]; exact hl.mem_D hx)

namespace Expansion

variable (e : Expansion p q)
include e

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C := by
  constructor
  · intro a
    have le := e.eq.le.trans (sup_le a.le (van_le.mpr (a.topJet e.neat hc e.mem)))
    refine ⟨le,e.formula.le.trans (sup_le le_sup_left
      ((combined_le_fil ⟨e.neat', hc, le⟩).mpr fun j hj => ?_))⟩
    exact (e.sub_fil a hj).trans (fil_mono e.le le_rfl)
  · intro b
    by_cases ne : C = ⊤
    · exact ne ▸ p.accepts_top
    obtain ⟨δ,hl,u,hd⟩ := e.diff (proper_of_le b.le ne)
    have ht := van_le.mp (le_sup_right.trans (e.eq.ge.trans b.le))
    refine ⟨e.le.trans b.le,e.first.ge.trans (test_sequence_of_section hl u ht e.K
      (fun j hj _ hx => (hd j hj).send hx) ?_)⟩
    rw [← e.eq]
    exact (combined_le_fil (b.flag e.neat' hc)).mp
      (le_sup_right.trans (e.formula.ge.trans b.order))

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) := by
  let K' (j : ℕ) := s.ctrl p.H ((m:ℕ)-j) (e.K j)
  have b := (e.accept s.neat).mp a
  have carries : s.Carries q.H (big m) (combined m e.K) (combined m K') := by
    apply Move.Carries.finset_sup
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← copies_mul hj]
    exact ((s.carries_ctrl (e.sub_fil a hj)).mono e.le).pow _
  have carries' : s.Carries q.H (big m) q.I (combined m K') :=
    carries.change (by rw [e.formula]; exact Same.add_left) (by rfl)
  obtain ⟨u,hu⟩ := s.exists_generator
  obtain ⟨t',ht',eq,he⟩ := a.contact_ratio e.neat e.mem hu
  rw [← e.eq] at he
  refine ⟨⟨neat_turn e.neat a, neat_turn e.neat' b, t', ht', he, K', ?_,
    carries'.ctrl_eq e.neat' b.le, ?_, ?_⟩⟩
  · unfold K'
    rw [e.first, Nat.sub_zero]
    rfl
  · intro j hj
    exact (s.ctrl_mono (e.sub j hj)).trans (s.ctrl_jets_le e.neat a.le a.order hj.le)
  · intro ne
    obtain ⟨δ,hl,hδ,hd⟩ := e.diff (s.proper_of_strict ne)
    obtain ⟨δ',hlift⟩ := s.lift hu δ
    have ht : van t' ≠ ⊤ := proper_of_le (le_sup_right.trans he.ge) ne
    refine ⟨δ', hlift.logs_strict hl, hlift.unit hδ eq (van_eq_top.not.mp ht), fun j hj => ?_⟩
    have hi := e.sub_fil a (j := j) (by omega)
    unfold K'
    rw [show (m:ℕ)-j = m-(j+1) + 1 by omega] at hi ⊢
    exact hlift.diffIn e.neat a.le hl hi (e.sub_fil a hj) (hd j hj)

end Expansion

namespace Expands

variable (h : p.Expands q)
include h

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C :=
  h.some.accept hc

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) :=
  h.some.turn a

lemma similar : Similar B p q := by
  refine Similar.coinduct (fun _ p q => p.Expands q) h ?_
  exact ⟨fun _ _ _ _ h _ _ hc => h.accept hc.neat, fun _ _ _ _ h _ _ _ _ _ a => h.turn a⟩

lemma pure {W : Ideal P.A} (hp : p.Pure W) : q.Pure W := by
  have a := (h.accept hp.neat).mp hp.accept
  refine ⟨hp.neat, a.le, le_antisymm a.order (sup_le q.le ?_)⟩
  obtain ⟨e⟩ := h
  rw [e.formula, ← copies_mul m.pos, Nat.sub_zero, pow_mul']
  refine le_trans ?_ ((pow_le_combined m.pos).trans le_sup_right)
  rw [e.first, hp.eq]
  exact Ideal.pow_right_mono pow_le_fil _

lemma permit (hn : ¬ gentle) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C :=
  (p.permitted_iff hn).mpr
    ⟨(h.accept hc).mpr ok.accept, fun hb ne W hp => ok.shield hb ne W (h.pure hp)⟩

lemma not_bad (hn : ¬ gentle) (hq : ¬ q.Bad B gentle) : ¬ p.Bad B gentle :=
  fun hp => hq ((q.bad_iff hn).mpr ((h.accept P.neat_m).mp hp.1))

end Expands

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Wall
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a wall

To upgrade a contact across an old border label, cut by
that wall (adding its marked power), then descend the cut
problem via coefficient expansion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

lemma accept_cut (hc : Neat C) :
    (p.cut B i).Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  constructor
  · intro a
    refine ⟨⟨a.le, le_sup_left.trans a.order⟩, ?_⟩
    by_cases e : C = ⊤
    · rw [e]; exact le_top
    exact fun _ hx => (hc.isPrime e).mem_of_pow_mem m
      (a.sub (Submodule.mem_sup_right (Ideal.pow_mem_pow hx m)))
  · rintro ⟨a,h⟩
    exact ⟨a.le, sup_le a.order ((Ideal.pow_right_mono h _).trans pow_le_fil)⟩

lemma turn_cut (h : Neat p.H) (x : Cross B B' s S)
    (a : (p.cut B i).Accept s.C) :
    (p.cut B i).turn s = (p.turn s).cut B' i := by
  obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
  have carries : s.Carries p.H m (p.cut B i).I ((p.turn s).cut B' i).I := by
    apply (s.carries_ctrl ha.order).sup
    rw [x.strict_of_le hi]
    simpa only [mul_one] using (s.carries_strict (H := p.H) hi).pow m
  exact Problem.ext rfl ((carries.ctrl_eq h a.le).trans
    (sup_eq_right.mpr ((p.turn s).cut B' i).le))

lemma similar_cut {p' : Problem P m}
    (h : Neat p.H) (h' : Neat p'.H) (sim : Similar B p p') :
    Similar B (p.cut B i) (p'.cut B i) := by
  refine Similar.coinduct (fun B q q' => ∃ p p', q = cut p B i ∧ q' = cut p' B i ∧
    Neat p.H ∧ Neat p'.H ∧ Similar B p p') ⟨_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,_,_,s⟩ _ _ hc
    rw [accept_cut hc.neat, accept_cut hc.neat, s.accept hc]
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,h,h',sim⟩ _ _ s _ x a
    obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
    have b := (sim.accept x.center).mp ha
    exact ⟨_,_,turn_cut h x a,turn_cut h' x ((accept_cut s.neat).mpr ⟨b,hi⟩),
      neat_turn h ha, neat_turn h' b, sim.turn x ha⟩

lemma wall_coeff (h : Fits B F p.H c) (hi : i ∉ F) :
    p.Wall B i (p.wallCoeff B i) := by
  refine ⟨rfl,?_⟩
  obtain ⟨t,e⟩ := (B.clean_wall i).exists_generator
  have hc : Clean ((p.cut B i).H ⊔ van t) (c+1) := by
    rw [e]; exact h.meets.clean_wall hi
  rw [wallCoeff, ← e]
  apply expands_coeff (p := p.cut B i) h.clean _ hc
  apply h.clean.mem_jets_of_pow hc (p.cut B i).le
  apply Submodule.mem_sup_right
  exact Ideal.pow_mem_pow (van_le.mp e.le) m

namespace Wall

variable {q : Problem P (big m)} (h : p.Wall B i q)
include h

lemma similar {p' : Problem P m} {q' : Problem P (big m)}
    (h' : p'.Wall B i q') (sim : Similar B p p') :
    Similar B q q' :=
  (h.expands.similar.symm.trans (similar_cut h.neat h'.neat sim)).trans h'.expands.similar

lemma accept (hc : Neat C) :
    q.Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  rw [← h.expands.accept hc, accept_cut hc]

lemma hit : q.Hit ↔ p.Hit ∧ i ∈ B.active := by
  rw [Hit, h.accept P.neat_m, le_m_iff, B.mem_active]

lemma turn (x : Cross B B' s S) (a : q.Accept s.C) :
    (p.turn s).Wall B' i (q.turn s) := by
  constructor
  · obtain ⟨b,hi⟩ := (h.accept s.neat).mp a
    change s.strict q.H = s.strict p.H ⊔ _
    rw [h.space, s.strict_sup b.le hi, x.strict_of_le hi]
  · have b := (h.expands.accept s.neat).mpr a
    rw [← turn_cut h.neat x b]
    exact h.expands.turn b

lemma bad (hm : gentle → m = 1) :
    q.Bad B gentle ↔ p.Bad B gentle ∧ i ∈ B.active := by
  rw [Bad, h.hit]
  exact ⟨fun ⟨⟨a,hi⟩,d⟩ => ⟨⟨a, fun hg => (h.deep_iff hi (hm hg)).mp (d hg)⟩,hi⟩,
    fun ⟨⟨a,d⟩,hi⟩ => ⟨⟨a,hi⟩, fun hg => (h.deep_iff hi (hm hg)).mpr (d hg)⟩⟩

lemma permit (hm : gentle → m = 1) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C := by
  obtain ⟨a,hi⟩ := (h.accept hc).mp ok.accept
  exact ⟨a, fun hb ne => (proper_of_le hi ne (hb i)).elim,
    fun ne => ((h.bad hm).mp (ok.bad ne)).1⟩

end Wall

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Simple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

lemma RegularSys.coeff {p : Sys X m} {V : Ideals X}
    (h : RegularSys x p) (hn : Neat (p x).H) (hv : Spread x V) :
    RegularSys x (fun y => (p y).coeff (V y)) := by
  have left := h.space.sup hv
  exact ⟨left, left.sup (Spread.finite_sup (Finset.range m)
    (fun j y => jets (p y).H j (p y).I ^ copies m j)
    (fun j => (h.space.jet hn h.ideal (p x).le j).pow _))⟩

namespace Family

variable {L : Family X m} {R : Finset ℕ}

lemma Valid.has_coeff (v : L.Valid F c) {p} (hp : L.has x p)
    {t} (ht : t ∈ p.topJet)
    (hm : Meets (X.border x) F (p.H ⊔ van t) (c+1)) :
    (L.descent F c).has x (p.coeff (van t)) :=
  ⟨⟨v.labels, (v.fit hp).le.trans le_sup_left, hm⟩, p, hp,
    Problem.expands_coeff (v.fit hp).clean ht hm.clean⟩

lemma Valid.descent (v : L.Valid F c) (h : L.Contact F c) :
    (L.descent F c).Valid F (c+1) where
  labels := v.labels
  fit h := h.1
  similar := by
    rintro x _ _ ⟨_,_,hp,e⟩ ⟨_,_,hp',e'⟩
    exact e.similar.symm.trans ((v.similar hp hp').trans e'.similar)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have hn := (v.fit nh.here).neat
    obtain ⟨t,ht,hm⟩ := h x _ nh.here
    obtain ⟨t,rt,rfl⟩ := Spread.extend_term t
    have rv := Spread.principal (x := x) (t := t) rt
    have jets : Spread x (fun y => (p y).topJet) :=
      reg.space.jet hn reg.ideal (p x).le _
    refine ⟨_, ?_, reg.coeff hn rv⟩
    filter_upwards [nh,jets.eventually_mem rt ht,(reg.space.sup rv).meets hm] with y hy hy' hy''
    exact v.has_coeff hy hy' hy''

lemma Solved.of_expands {K : Family X (big m)}
    (solve : K.Solved gentle) (hn : ¬ gentle)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Expands q) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine .finish (fun x p hp => ?_)
    obtain ⟨q,hq,h⟩ := rel x p hp
    exact h.not_bad hn (done x q hq)
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,h⟩ := rel x p hp
      exact h.permit hn (s.center x).neat (ok x q hq)
    refine .step s ok' (ih ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,h⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,h.turn (ok'.accept hp)⟩

lemma full_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Contact F c) : L.Solved gentle := by
  by_cases hg : gentle
  · exact .finish (fun x p hp => (h x p hp).not_bad (v.fit hp) hg (hm hg))
  · have solv := ind (gentle := gentle) dim (v.descent h) fun hh => (hg hh).elim
    refine Solved.of_expands solv hg (fun x p hp => ?_)
    obtain ⟨t,ht,meet⟩ := h x p hp
    exact ⟨_, v.has_coeff hp ht meet, Problem.expands_coeff (v.fit hp).clean ht meet.clean⟩

variable {i : ℕ}

lemma Valid.wall (v : L.Valid F c) (old : i ∈ X.labels) (hi : i ∉ F) :
    (L.wall i).Valid (insert i F) (c+1) where
  labels := Finset.insert_subset old v.labels
  fit := by
    rintro x q ⟨p,hp,h⟩
    rw [h.space]
    exact (v.fit hp).wall old hi
  similar := by
    rintro x _ _ ⟨_,hp,h⟩ ⟨_,hp',h'⟩
    exact h.similar h' (v.similar hp hp')
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have rw : Spread x (fun y => (X.border y).wall i) := Spread.wall i
    have rc : RegularSys x (fun y => (p y).cut (X.border y) i) :=
      ⟨reg.space, reg.ideal.sup (rw.pow m)⟩
    refine ⟨fun y => (p y).wallCoeff (X.border y) i, ?_,
      rc.coeff (v.fit nh.here).neat rw⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,Problem.wall_coeff (v.fit hy) hi⟩

lemma Contact.after (h : L.Contact R c) (v : L.Valid F c)
    {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Contact R c := by
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).turn (v.fit hp).neat (s.cross y) (ok.accept hp)

lemma Solved.of_wall {K : Family X (big m)} (solve : K.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact (insert i R) c)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Wall (X.border x) i q)
    (cont : ∀ {X : Scene k} {L : Family X m}, X.DimLE d → L.Valid F c →
      R ⊆ X.labels → L.Contact R c → L.Solved gentle) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine cont dim v old (fun x p hp => ?_)
    obtain ⟨q,hq,w⟩ := rel x p hp
    exact (h x p hp).remove (v.fit hp) le
      (fun hi bad => done x q hq ((w.bad hm).mpr ⟨bad,hi⟩))
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,w⟩ := rel x p hp
      exact w.permit hm (s.center x).neat (ok x q hq)
    refine .step s ok' (ih (s.dim dim) (v.after ok') (old.trans s.labels)
      (h.after v ok') ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,w⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,w.turn (s.cross y) (ok.accept hq)⟩

lemma solve_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact R c) : L.Solved gentle := by
  induction R using Finset.strongInductionOn generalizing X with
  | _ R ih =>
    by_cases hr : R ⊆ F
    · exact full_contact ind dim v hm (hr.antisymm le ▸ h)
    obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hr
    have le' : F ⊆ R.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hf hj, le hj⟩
    have solv := ind (gentle := gentle) dim (v.wall (old hi) hf)
      (fun hg => by rw [hm hg, big_one])
    rw [← Finset.insert_erase hi] at h
    refine Solved.of_wall solv dim v hm le' ((R.erase_subset i).trans old) h ?_
      (fun dim v => ih _ (Finset.erase_ssubset hi) dim v le')
    intro x p hp
    have w := Problem.wall_coeff (v.fit hp) hf
    exact ⟨_, ⟨_,hp,w⟩, w⟩

lemma solve_simple (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Simple) : L.Solved gentle :=
  solve_contact ind dim v hm v.labels le_rfl
    (fun x p hp => (h x p hp).contact (v.fit hp).clean)

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Strip
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endgame for bounded problems

If a set T of nonfrozen labels has weight at least m,
its stratum within the subspace H is an intrinsic permissible center.
At final bound zero, we can strip away such strata until there are none.
In gentle mode we use final bound one; T may be taken of size one and
the move along a codimension one stratum preserves linear terms.
This file gives the local calculus for these steps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

namespace Move

/-- A move along a codimension one subspace within H
remains immersive on linear coordinates. -/
lemma reflects_linear (s : Move P Q) {H I : Ideal P.A}
    (h : Clean H c) (hc : Clean s.C (c+1)) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤)
    (hi : I.map s.φ ≤ fil (s.strict H) Q.m 2) :
    I ≤ fil H P.m 2 := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs] at ne hi
    exact s.order_le_passive hs h.neat ne hi
  have hs' := s.clean_strict h le
  have nh := proper_of_le le hs
  intro x hx
  have hx' := hi (Ideal.mem_map_of_mem s.φ hx)
  by_contra sharp
  have hlin := (h.section_iff nh).mpr sharp
  have hvan : Clean (van x) 1 := by
    have := (clean_bot.section_iff bot_ne_top).mpr
      (fun hyp => sharp (fil_mono bot_le le_rfl hyp))
    rwa [bot_sup_eq] at this
  have : x ∈ fil s.C P.m 2 := by
    by_contra dn
    have := (s.transverse hc le h hvan hlin ((hc.section_iff hs).mpr dn)).1
    rw [map_van] at this
    exact (hs'.section_iff ne).mp this hx'
  have := s.isLocal hs
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ‹x ∈ fil s.C P.m 2›
  have hsY : y ∉ fil H P.m 2 := fun e => sharp (Ideal.add_mem _ e (pow_le_fil hz))
  have hz' : s.φ z ∈ fil (s.strict H) Q.m 2 := by
    have := Ideal.mem_map_of_mem s.φ hz
    rw [Ideal.map_pow] at this
    exact pow_le_fil (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) 2 this)
  rw [map_add, Ideal.add_mem_iff_left _ hz'] at hx'
  have e := ((h.section_iff nh).mpr hsY).eq_of_le hc (sup_le le (van_le.mpr hy)) hs
  apply (s.grade_E hs h.neat le ne).not_le
  rw [E, ← e, Ideal.map_sup, map_van]
  exact sup_le (s.map_le_strict.trans le_fil) (van_le.mpr hx')

end Move

namespace Problem

variable {r t : ℕ}

namespace Bound

section

variable (h : p.Bound B F c w r) (heavy : Heavy m F w T) (labels : T ⊆ B.labels)
include h heavy labels

lemma stratum_accept : p.Accept (p.stratum B T) := by
  refine ⟨le_sup_left, (h.order_iff (h.stratum_center heavy labels) le_sup_left _).mpr ?_⟩
  rw [Nat.sub_eq_zero_of_le heavy.union_ge, fil_zero]
  exact le_top

lemma stratum_le {q : Problem P m} (sim : Similar B p q) :
    q.stratum B T ≤ p.stratum B T :=
  sup_le ((sim.accept (h.stratum_center heavy labels)).mp (h.stratum_accept heavy labels)).le
    le_sup_right

lemma stratum_eq {q : Problem P m} (sim : Similar B p q) (h' : q.Bound B F c w r) :
    p.stratum B T = q.stratum B T :=
  le_antisymm (h'.stratum_le heavy labels sim.symm) (h.stratum_le heavy labels sim)

lemma stratum_permit : p.Permitted B gentle (p.stratum B T) := by
  have a := h.stratum_accept heavy labels
  obtain ⟨i,hi,pos⟩ := heavy.exists_pos
  refine ⟨a, fun hb ne =>
    (B.mem_active.mp ((stratum_proper.mp ne).2 hi) (hb i)).elim,
    fun ne => ⟨a.hit ne, fun _ => ?_⟩⟩
  exact h.divides.trans ((sup_le_sup le_rfl ((B.mon_le_wall (labels hi) pos).trans
    (B.le_zone ((stratum_proper.mp ne).2 hi)))).trans le_fil)

end

lemma strip (h : p.Bound B F c w (stop gentle))
    (heavy : Heavy m F w T) (card : gentle → T.card = 1)
    (x : Cross B B' s (F ∪ T)) (e : p.stratum B T = s.C) :
    (p.turn s).Bound B' F c (reweight w B.n (F ∪ T) m 0) (stop gentle) := by
  have labels : T ⊆ B.labels := Finset.subset_union_right.trans x.center.labels
  have a := e ▸ h.stratum_accept heavy labels
  by_cases hg : gentle
  · rw [stop_one hg] at h ⊢
    have hc := (h.stratum_fit heavy labels).clean
    rw [card hg, e] at hc
    refine h.turn_of_order x a (by rw [fil_zero]; exact le_top)
      (fun _ => heavy.union_ge) ?_
    exact fun ne hi => s.reflects_linear h.fit.clean hc a.le ne (s.map_le_ctrl.trans hi)
  · rw [stop_zero hg] at h ⊢
    exact h.turn x a (by rw [fil_zero]; exact le_top)

end Bound

/-! ## Termination measure for stripping -/

lemma Bound.simple_terminal (h : p.Bound B F c w (stop gentle))
    (cold : ∀ T, ¬ p.Hot B F w 0 T) : p.Simple := by
  intro ne ord
  have e : weight w (B.active \ F) = weight w B.active := by
    have hw := weight_union w (Finset.disjoint_sdiff (s := F) (t := B.active))
    rw [Finset.union_sdiff_of_subset (h.fit.active ne),
      weight_zero_iff.mpr h.null, zero_add] at hw
    exact hw.symm
  have lt : weight w B.active < m := by
    rw [← e]
    exact not_le.mp fun hw => cold _ ⟨⟨Finset.disjoint_sdiff, hw⟩, fun _ _ => Nat.zero_le _,
      stratum_proper.mpr ⟨ne,Finset.sdiff_subset⟩⟩
  have hit : p.Hit := ⟨le_m ne, ord.trans (fil_anti (Nat.le_succ _))⟩
  apply h.low hit
  refine (h.residual_order B.center_max hit.le _).mpr (ord.trans (fil_anti ?_))
  have : stop gentle ≤ 1 := stop_le
  omega

namespace Hot

lemma of_strip (x : Cross B B' s (F ∪ T))
    (e : p.stratum B T = s.C)
    (lo : weight w (F ∪ T) - m < t)
    (h : (p.turn s).Hot B' F (reweight w B.n (F ∪ T) m 0) t R) :
    p.Hot B F w t R ∧ R ≠ T := by
  have fresh : B.n ∉ R := by
    intro hm
    have := h.ge B.n hm
    rw [reweight_new, add_zero] at this
    exact not_le_of_gt lo this
  have old (i) (hi : i ∈ R) : i ≠ B.n := fun eq => fresh (eq ▸ hi)
  constructor
  · have hw := h.heavy.weight_ge
    rw [weight_reweight fresh] at hw
    refine ⟨⟨h.heavy.disjoint,hw⟩, fun i hi => ?_,
      stratum_proper.mpr ⟨s.proper_of_strict ((stratum_proper.mp h.proper).1),
        fun _ hi => x.active_old (old _ hi) (h.active hi)⟩⟩
    have := h.ge i hi
    rwa [reweight_old (old i hi)] at this
  · rintro rfl
    apply h.proper
    unfold stratum at e
    change s.strict p.H ⊔ B'.zone R = ⊤
    rw [x.zone_strict Finset.subset_union_right,
      ← s.strict_sup (le_sup_left.trans e.le) (le_sup_right.trans e.le), e, s.strict_center]

end Hot

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Bounded
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

lemma Valid.stratum (v : L.Valid F c) (b : L.Bounded F c w r)
    (heavy : Heavy m F w T) (labels : T ⊆ X.labels) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = F ∪ T ∧
      ∀ y p, L.has (s.f y) p →
        p.stratum (X.border (s.f y)) T = (s.move y).C := by
  exact v.step (fun x p => p.stratum (X.border x) T) _
    (fun x p q hp hq =>
      (b x p hp).stratum_eq heavy labels (v.similar hp hq) (b x q hq))
    (fun _ _ _ h => h.space.sup (Spread.zone T))
    (fun x p hp => ⟨(b x p hp).stratum_center heavy labels,
      (b x p hp).stratum_permit heavy labels⟩)

lemma cool
    (hm : gentle → m = 1)
    (cont : ∀ {X : Scene k} {L : Family X m} {w}, X.DimLE d → L.Valid F c →
      L.Bounded F c w (stop gentle) → L.Cold F w t → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w (t+1))
    (pool : Finset (Finset ℕ))
    (contains : ∀ x p, L.has x p → ∀ T, p.Hot (X.border x) F w t T → T ∈ pool) :
    L.Solved gentle := by
  induction pool using Finset.strongInductionOn generalizing X w with
  | _ pool ih =>
    by_cases done : L.Cold F w t
    · exact cont dim v b done
    unfold Cold at done
    push Not at done
    obtain ⟨x,p,hp,hex⟩ := done
    obtain ⟨T,hT,card,lt⟩ := Problem.Hot.select (b x p hp).null hex (cold x p hp)
    obtain ⟨Y,s,ok,a,e⟩ := v.stratum (gentle := gentle) b hT.heavy hT.labels
    have cr (y) : Cross (X.border (s.f y)) (Y.border y) (s.move y) (F ∪ T) :=
      a ▸ s.cross y
    refine .step s ok (ih _ (Finset.erase_ssubset (contains x p hp T hT))
      (w := reweight w X.n (F ∪ T) m 0) (s.dim dim) (v.after ok) ?_ ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).strip hT.heavy (fun hg => card (hm hg)) (cr y) (e y p hp)
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      exact cold _ p hp R
        (Problem.Hot.of_strip (cr y) (e y p hp) (lt.trans (Nat.lt_succ_self _)) hr).1
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      obtain ⟨hr',ne⟩ := Problem.Hot.of_strip (cr y) (e y p hp) lt hr
      exact Finset.mem_erase.mpr ⟨ne,contains _ p hp R hr'⟩

lemma cold_finish (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w t) : L.Solved gentle := by
  induction t generalizing X w with
  | zero =>
    exact solve_simple ind dim v hm
      (fun x p hp => (b x p hp).simple_terminal (cold x p hp))
  | succ _ ih =>
    exact cool hm ih dim v b cold X.labels.powerset
      (fun _ _ _ _ h => Finset.mem_powerset.mpr h.labels)

lemma solve_stop (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w (stop gentle)) : L.Solved gentle :=
  cold_finish (t := X.labels.sup w + 1) ind hm dim v b
    (fun _ _ _ _ h => Nat.not_succ_le_self _ h.bound)

section
variable {a : ℕ+}

lemma Valid.companion (v : L.Valid F c) (b : L.Bounded F c w a) :
    (L.companion w a).Valid F c where
  labels := v.labels
  fit := by rintro x _ ⟨_,hp,rfl⟩; exact v.fit hp
  similar := by
    rintro x _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (b x p hp).similar_companion (b x q hq) (v.similar hp hq)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have mon : Spread x (fun y => (X.border y).mon w) :=
      Spread.prod X.labels (fun i y => (X.border y).wall i ^ w i)
        (fun i => (Spread.wall i).pow _)
    refine ⟨fun y => (p y).companion (X.border y) w a, ?_, reg.space,
      reg.space.sup ((reg.ideal.pow a).sup ((reg.ideal.quot mon).pow m))⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,rfl⟩

lemma simple_companion (b : L.Bounded F c w a) : (L.companion w a).Simple := by
  rintro x _ ⟨p,hp,rfl⟩
  exact (b x p hp).simple_companion

lemma Solved.of_companion {K : Family X (m*a)} (solve : K.Solved False)
    (hr : gentle → 2 ≤ (a:ℕ)) (ha : r+1 = (a:ℕ))
    (cont : ∀ {X : Scene k} {L : Family X m} {w},
      X.DimLE d → L.Valid F c → L.Bounded F c w r → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w a)
    (rel : ∀ x p, L.has x p → K.has x (p.companion (X.border x) w a)) :
    L.Solved gentle := by
  induction solve generalizing w with
  | finish done =>
    exact cont dim v (fun x p hp => (b x p hp).lower ha (done x _ (rel x p hp)))
  | @step X Y K s ok _ ih =>
    have ok' : L.Allows gentle s :=
      fun x p hp => (b x p hp).permit_of_companion hr (s.center x).neat
        (ok _ _ (rel x p hp))
    refine .step s ok' (ih (w := reweight w X.n s.A m a)
      (s.dim dim) (v.after ok') ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).turn_of_companion (s.cross y) (ok.accept (rel _ p hp))
    · rintro y _ ⟨p,hp,rfl⟩
      exact ⟨_, rel _ p hp, (b _ p hp).turn_companion (s.cross y)
        (ok.accept (rel _ p hp))⟩

end

lemma solve_bounded (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w r) : L.Solved gentle := by
  induction r generalizing X w with
  | zero => exact solve_stop ind hm dim v (b.mono (Nat.zero_le _))
  | succ r ih =>
    by_cases low : r+1 ≤ stop gentle
    · exact solve_stop ind hm dim v (b.mono low)
    let a : ℕ+ := ⟨r+1, Nat.succ_pos r⟩
    change L.Bounded F c w a at b
    have hr (hg : gentle) : 2 ≤ (a:ℕ) := by
      rw [stop_one hg] at low
      exact not_le.mp low
    have solv := solve_simple ind dim (v.companion b) False.elim (simple_companion b)
    exact Solved.of_companion solv hr rfl ih dim v b (fun _ p hp => ⟨p,hp,rfl⟩)

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Start
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The initial center

Eventually the jet ideal is either the subspace ideal or the unit ideal.
This stabilization is open and, for sufficiently high jet level, transfers
across similarity. At a common such level the jet ideal is a well-defined
permissible center, and the transforms over it have bounded order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {r : ℕ}

lemma start_proper (h : Neat p.H) :
    p.start r ≠ ⊤ ↔ p.H ≠ ⊤ ∧ p.I ≤ fil p.H P.m (r+1) := by
  constructor
  · intro ne
    have hh := proper_of_le le_start ne
    exact ⟨hh,(h.flag_m hh).detect_order.mpr (le_m ne)⟩
  · rintro ⟨ne,hp⟩
    exact le_m_iff.mp ((h.flag_m ne).detect_order.mp hp)

lemma start_eq (h : Neat p.H) (le : p.I ≤ p.H) : p.start r = p.H :=
  le_antisymm ((Flag.detect_order ⟨h,h,le_rfl⟩).mp (le.trans le_fil)) le_start

lemma exists_ready (h : Neat p.H) : ∃ r, p.Ready r := by
  by_cases hp : p.I ≤ p.H
  · exact ⟨0,.inl (start_eq h hp)⟩
  obtain ⟨r,g⟩ := exists_grade P.proper hp
  refine ⟨r,.inr (by_contra fun ne => g.not_le ((start_proper h).mp ne).2)⟩

namespace Ready

variable (hr : p.Ready r)
include hr

lemma mono (h : Neat p.H) {r' : ℕ} (le : r ≤ r') : p.Ready r' := by
  rcases hr with a|a
  · exact .inl (start_eq h (le_jets.trans a.le))
  · exact .inr (top_unique (a.ge.trans (jets_step le)))

lemma permit (h : Neat p.H) : p.Permitted B gentle (p.start r) := by
  rcases hr with e|e
  · have le : p.I ≤ p.H := le_jets.trans e.le
    have a : p.Accept p.H := ⟨le_rfl, le.trans le_fil⟩
    rw [e]
    exact ⟨a, fun _ _ _ hp => le_antisymm hp.le (hp.le_of_accept a h),
      fun ne => ⟨a.hit ne, fun _ => le.trans (le_sup_left.trans le_fil)⟩⟩
  · rw [e]; exact p.permits_top

lemma transfer {q : Problem P m} (h : Fits B F p.H c) (h' : Fits B F q.H c)
    (sim : Similar B p q) (large : (m:ℕ) ≤ r) :
    q.Ready r ∧ p.start r = q.start r := by
  by_cases e : p.start r = ⊤
  · have eq : q.start r = ⊤ := by
      by_contra ne
      obtain ⟨nq,g⟩ := (start_proper h'.neat).mp ne
      have a : q.Hit := ⟨le_m nq, g.trans (fil_anti (large.trans (Nat.le_succ _)))⟩
      have b := sim.hit.mpr a
      exact (start_proper h.neat).mpr
        ⟨b.proper,(sim.order_iff h h' B.center_max b _).mpr g⟩ e
    exact ⟨.inr eq,e.trans eq.symm⟩
  · have b := (sim.accept (hr.center h)).mp hr.accept
    have eq := h'.clean.eq_of_le (hr.fits h).clean b.le e
    have eq' := start_eq (r := r) h'.neat (b.sub.trans eq.ge)
    exact ⟨.inl eq', (eq'.trans eq).symm⟩

lemma start_bound (h : Fits B F p.H c) (x : Cross B B' s S) (e : p.start r = s.C) :
    (p.turn s).Bound B' F c 0 r := by
  refine bound_zero (fit_turn h x (e ▸ hr.accept)) (fun hit high => ?_)
  have ne : s.strict p.H ≠ ⊤ := hit.proper
  rcases hr with hh|hh
  · exact ne (by rw [← hh, e, s.strict_center])
  · have hs := e.symm.trans hh
    apply (start_proper h.neat).mpr _ hh
    refine ⟨s.proper_of_strict ne, ?_⟩
    change s.ctrl p.H m p.I ≤ fil (s.strict p.H) _ _ at high
    rw [s.strict_passive hs] at ne high
    exact s.order_le_passive hs h.neat ne (s.map_le_ctrl.trans high)

end Ready

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Algorithm
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving arbitrary valid families

Final induction on dimension minus codimension.
To start with a bounded problem, use compactness to
choose a uniform sufficiently high jet level.
The jet ideals then give a global permissible center;
over it the family becomes bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

lemma RegularSys.start {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) (r : ℕ) :
    Spread x (fun y => (p y).start r) :=
  reg.space.jet h reg.ideal (p x).le r

lemma RegularSys.ready {p : Sys X m} (reg : RegularSys x p)
    (h : Neat (p x).H) {r : ℕ} (hr : (p x).Ready r) :
    ∀ᶠ y in 𝓝 x, (p y).Ready r := by
  rcases hr with e|e
  · exact ((reg.start h r).eventually_eq reg.space e).mono fun _ => Or.inl
  · exact ((reg.start h r).eventually_eq Spread.top e).mono fun _ => Or.inr

namespace Family

variable {L : Family X m}

lemma Valid.ready (v : L.Valid F c) :
    ∃ r, (m:ℕ) ≤ r ∧ ∀ x p, L.has x p → p.Ready r := by
  let P (r : ℕ) (x : X.X) := ∀ p, L.has x p → p.Ready (max r m)
  have mono : Monotone P := fun _ _ le _ h p hp =>
    (h p hp).mono (v.fit hp).neat (max_le_max le le_rfl)
  have localize (x : X.X) : ∃ r, ∀ᶠ y in 𝓝 x, P r y := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have h := (v.fit nh.here).neat
    obtain ⟨r,hr⟩ := Problem.exists_ready h
    refine ⟨r, ?_⟩
    filter_upwards [nh,reg.ready h (hr.mono h (le_max_left r (m:ℕ)))] with y hy hry
    exact fun _ hq =>
      (hry.transfer (v.fit hy) (v.fit hq) (v.similar hy hq) (le_max_right ..)).1
  obtain ⟨r,hr⟩ := compact_directed isCompact_univ P mono.directed_le
    (fun x _ => localize x)
  exact ⟨_,le_max_right ..,fun x => hr x trivial⟩

lemma goal_step (ind : Goal k d (c+1)) : Goal k d c := by
  intro X m F L gentle dim v hm
  obtain ⟨r,large,h⟩ := v.ready
  obtain ⟨Y,s,ok,_,e⟩ := v.step (gentle := gentle) (fun _ p => p.start r) F
    (fun x p _ hp hq =>
      ((h x p hp).transfer (v.fit hp) (v.fit hq) (v.similar hp hq) large).2)
    (fun _ _ hp reg => reg.start (v.fit hp).neat _)
    (fun x p hp => ⟨(h x p hp).center (v.fit hp), (h x p hp).permit (v.fit hp).neat⟩)
  refine .step s ok (solve_bounded (w := 0) (r := r) ind hm (s.dim dim) (v.after ok) ?_)
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).start_bound (v.fit hp) (s.cross y) (e y p hp)

lemma goal_high (high : d < c) : Goal k d c := by
  intro X m F L gentle dim v _
  exact .finish (fun x _ hp bad => not_le_of_gt high
    (((v.fit hp).clean.le_dim bad.1.proper).trans (dim x)))

lemma goal_ind (t : ℕ) (high : d < c + t) : Goal k d c := by
  induction t generalizing c with
  | zero => exact goal_high high
  | succ t ih => exact goal_step (ih (by omega))

theorem Valid.solved (v : L.Valid F c) (hm : gentle → m = 1) :
    L.Solved gentle :=
  let ⟨d,dim⟩ := X.exists_dim
  goal_ind (d+1) (by omega) dim v hm

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution


open AlgebraicGeometry CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology

variable {ι : Type} {X : ι → Scheme.{0}}

attribute [local instance] sigma_open

attribute [local instance] sigma_closed

lemma sigma_ideal [Finite ι] (I : ∀ i, (X i).IdealSheafData) :
    ∃ J : (∐ X).IdealSheafData, ∀ i, J.comap (Sigma.ι X i) = I i := by
  let := Fintype.ofFinite ι
  refine ⟨∏ j, (I j).map (Sigma.ι X j), fun i => ?_⟩
  rw [IdealSheafData.comap_prod, Finset.prod_eq_single_of_mem i (Finset.mem_univ i), IdealSheafData.comap_map]
  intro j _ ne
  rw [one_eq_top, ← support_eq_bot_iff, support_comap, support_map]
  apply bot_unique
  intro x hx
  obtain ⟨y,e⟩ := closure_minimal (Set.image_subset_range ..)
    (Sigma.ι X j).isClosedMap.isClosed_range
    (show Sigma.ι X i x ∈ closure ((Sigma.ι X j) '' ((I j).support : Set (X j))) from hx)
  cases (sigmaι_eq_iff ..).mp e
  exact (ne rfl).elim

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace Step

variable (s : Step X Y)

/-- The exceptional ideal. -/
def exceptional : Y.X.IdealSheafData := s.C.comap s.f

/-- Controlled transform with marking one. -/
def transform (I : X.X.IdealSheafData) : Y.X.IdealSheafData :=
  (I.comap s.f).quotBy s.exceptional

lemma exceptional_stalk (y : Y.X) :
    s.exceptional.stalk y = (s.move y).E := stalk_comap ..

lemma exceptional_wall : Y.wall X.n = s.exceptional := by
  rw [s.walls, Scene.newWall, ite_eq_left rfl]
  rfl

lemma transform_stalk (I : X.X.IdealSheafData) (y : Y.X) :
    (s.transform I).stalk y = (s.move y).strict (I.stalk (s.f y)) := by
  rw [transform, stalk_quotBy _ s.exceptional.fg, stalk_comap, exceptional_stalk]
  rfl

structure Suitable (gentle : Prop) (I : X.X.IdealSheafData) : Prop where
  le : I ≤ s.C
  avoids : ∀ x, X.Good gentle I x → s.C.stalk x = ⊤
  shield : ∀ x, s.C.stalk x ≠ ⊤ → (X.border x).Bare →
    Neat (P := X.place x) (I.stalk x) → s.C.stalk x = I.stalk x

end Step

/-- There is a finite run ending in the good condition everywhere. -/
inductive Run (gentle : Prop) : (X : Scene k) → X.X.IdealSheafData → Prop
  | finish {X : Scene k} {I : X.X.IdealSheafData}
      (h : ∀ x, X.Good gentle I x) : Run gentle X I
  | step {X Y : Scene k} {I : X.X.IdealSheafData}
      (s : Step X Y) (h : s.Suitable gentle I)
      (rest : Run gentle Y (s.transform I)) : Run gentle X I

section

lemma good (x : X.X) :
    X.Good gentle I x ↔ ¬ (start I x).Bad (X.border x) gentle := by
  have fit : Fits (X.border x) ∅ (start I x).H 0 := fits_bot
  constructor
  · rintro (e|⟨g,t,ht,h⟩)
    · exact fun bad => bad.1.proper_I e
    · exact Problem.Contact.not_bad
        ⟨t,ht,by change Meets _ _ (⊥ ⊔ _) _; rw [bot_sup_eq]; exact h⟩ fit g rfl
  · intro hn
    by_cases e : I.stalk x = ⊤
    · exact .inl e
    have hit : (start I x).Hit :=
      ((start I x).accept_one_iff).mpr (le_m e)
    have g : gentle := by_contra fun hg => hn ⟨hit, fun H => (hg H).elim⟩
    obtain ⟨t,ht,h⟩ := Problem.contact_of_not_bad fit hn
    exact .inr ⟨g,t,ht,by rw [← bot_sup_eq (van t)]; exact h⟩

lemma start_turn (s : Step X Y) (I : X.X.IdealSheafData) (y : Y.X) :
    (start I (s.f y)).turn (s.move y) = start (s.transform I) y := by
  refine Problem.ext (s.move y).strict_bot ?_
  change (s.move y).ctrl ⊥ 1 (I.stalk (s.f y)) = (s.transform I).stalk y
  unfold Move.ctrl
  rw [s.transform_stalk, (s.move y).strict_bot, bot_sup_eq, pow_one]
  rfl

lemma of_solved {L : Family X 1} (solve : L.Solved gentle)
    (hL : ∀ x, L.has x (start I x)) :
    Run gentle X I := by
  induction solve with
  | finish done => exact .finish (fun x => (good x).mpr (done _ _ (hL x)))
  | step s ok _ ih =>
    refine .step s ⟨?_,?_,?_⟩ (ih (fun y => ⟨_,hL _,start_turn s _ y⟩))
    · exact (le_iff_stalk ..).mpr fun x => (ok _ _ (hL x)).accept.sub
    · exact fun x g => by_contra fun ne =>
        (good x).mp g ((ok _ _ (hL x)).bad ne)
    · exact fun x ne hb hn => (ok _ _ (hL x)).shield hb ne _
        ⟨hn,bot_le,(fil_one bot_le).symm⟩

end

/-- The principalization algorithm (`gentle := False`) and
the variant used for extending horizontal borders (`gentle := True`). -/
theorem Scene.run (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) :
    Run gentle X I := by
  let L : Family X 1 := ⟨fun x p => p = start I x⟩
  have v : L.Valid ∅ 0 := by
    refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact fits_bot
    · rintro x _ _ rfl rfl; rfl
    · intro x
      exact ⟨start I, Filter.Eventually.of_forall (fun _ => rfl),
        Spread.bot, Spread.stalk I⟩
  exact of_solved (v.solved (fun _ => rfl)) (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_SceneBorder
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge from scenes to strict normal crossings
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

lemma neat_ker [Smooth f] (i : Y ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ f)] (x : X) :
    Neat (P := site (f.smoothAt x)) (i.ker.stalk x) := by
  have h : f.SmoothIdeal i.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨inferInstance,fun _ => f.smoothAt _⟩
  by_cases e : i.ker.stalk x = ⊤
  · rw [e]; exact neat_top
  obtain ⟨_,_,z,hz,eq⟩ := h.coord x ((mem_support_iff_stalk_ne_top _).mpr e)
  rw [eq]
  have h' : (site (f.smoothAt x)).Coord z := hz
  exact h'.clean.neat

lemma clean_closed [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    {hx : f.SmoothAt (i y)} {hy : (i ≫ f).SmoothAt y}
    {I : Ideal (X.Os (i y))} (ne : i.ker.stalk (i y) ≠ ⊤)
    (hc : CleanAt hx (i.ker.stalk (i y)) c)
    (h : CleanAt hx I d)
    (ht : CleanAt hx (i.ker.stalk (i y) ⊔ I) (c+d)) :
    CleanAt hy (I.map (i.mapOs y)) d := by
  by_cases e : I = ⊤
  · rw [e, Ideal.map_top]; exact clean_top
  obtain ⟨z,_,hz⟩ := hc ne
  obtain ⟨w,_,hw⟩ := h e
  have hz' := ht.coord (sup_proper ne e) (z := Sum.elim z w)
    (by rw [gen_elim, hz, hw]; rfl) (by simp)
  have hu : f.Coord (i y) (Sum.elim z w) := hz'
  have hv : (site hy).Coord (i.mapOs y ∘ w) :=
    hu.closed_sum (i.fpAt y) hz.symm
  change gen (R := X.Os (i y)) w = I at hw
  erw [← hw, map_gen]
  exact hv.clean_fin

variable {ι κ : Type} {D : ι → X.IdealSheafData}

lemma clean_snc {x : X} {hx : f.SmoothAt x} [Finite κ]
    (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    CleanAt hx (⨆ i, (D (e i)).stalk x) (Nat.card κ) := by
  rw [← stalk_iSup]
  by_cases eq : (⨆ i, D (e i)).stalk x = ⊤
  · rw [eq]; exact clean_top
  obtain ⟨t,ht,_,eq⟩ := (h.sncAt x).exists_coord_range he
    ((mem_support_iff_stalk_ne_top _).mpr eq)
  rw [eq]
  exact Place.Coord.clean (P := site hx) (z := t) ht

end

namespace Scene

variable {X : Scene k} {ι : Type}

lemma snc (X : Scene k) [Finite ι] {e : ι → ℕ} (he : Function.Injective e) :
    X.π.SNC (X.wall ∘ e) := by
  refine ⟨inferInstance,inferInstance,fun _ => fg _,fun x => ?_⟩
  let a : Hom.active x (X.wall ∘ e) → ℕ := e ∘ Subtype.val
  have h := X.clean_range x (show Function.Injective a from he.comp Subtype.val_injective)
  have ne : (⨆ i, (X.wall (a i)).stalk x) ≠ ⊤ := by
    apply (le_m_iff (P := X.place x)).mp
    exact iSup_le fun i => le_m ((mem_support_iff_stalk_ne_top _).mp i.property)
  have gen' (i) : ∃ t : X.X.Os x, van t = (X.wall (a i)).stalk x :=
    ((X.border x).clean_wall (a i)).exists_generator
  choose t ht using gen'
  have eq : gen t = (⨆ i, (X.wall (a i)).stalk x) :=
    (gen_eq_iSup_van t).trans (iSup_congr ht)
  exact ⟨t,h.coord ne eq rfl,fun i => (ht i).symm⟩

variable {C : X.X.IdealSheafData}

namespace Center

lemma smooth (h : X.Center ∅ C) : Smooth (C.subschemeι ≫ X.π) :=
  (Hom.smoothIdeal_iff.mp h.smoothIdeal).1

lemma clean (h : X.Center ∅ C) (z : C.subscheme)
    (hz : (C.subschemeι ≫ X.π).SmoothAt z) (T : Finset ℕ) :
    CleanAt hz (T.sup fun i => ((X.wall i).comap C.subschemeι).stalk z) T.card := by
  obtain ⟨c,hc⟩ := h (C.subschemeι z)
  have := C.fg_iff_fp.mp C.fg
  have mem : C.subschemeι z ∈ (C.support : Set X.X) := by
    rw [← C.range_subschemeι]
    exact Set.mem_range_self _
  have hT := X.cleanAt (C.subschemeι z) T
  simp_rw [Finset.sup_eq_iSup, stalk_comap, ← Ideal.map_iSup, ← Finset.sup_eq_iSup]
  apply clean_closed (c := c) (h := hT)
  · rw [C.ker_subschemeι]
    exact (mem_support_iff_stalk_ne_top _).mp mem
  · rw [C.ker_subschemeι]; exact hc.clean
  · rw [C.ker_subschemeι]; exact hc.meets T (by simp)

/-- The induced scene on a transverse center. -/
def scene (h : X.Center ∅ C) : Scene k where
  X := C.subscheme
  π := C.subschemeι ≫ X.π
  smooth := h.smooth
  compact := QuasiCompact.compactSpace_of_compactSpace C.subschemeι
  n := X.n
  wall i := (X.wall i).comap C.subschemeι
  past z i hi := by rw [stalk_comap, X.past _ i hi, Ideal.map_top]
  clean z T := h.clean z _ T

lemma bare_scene (h : X.Center ∅ C) (z : C.subscheme) :
    (h.scene.border z).Bare ↔ (X.border (C.subschemeι z)).Bare := by
  change (∀ i, ((X.wall i).comap C.subschemeι).stalk z = ⊤) ↔ _
  simp only [stalk_comap, map_top_iff]
  rfl

end Center

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Journey
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Keeping track of the interior
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Step

variable (s : Step X Y) {y : Y.X}

/-- The center avoids the image of `j`. -/
def Avoids (j : U ⟶ X.X) : Prop := ∀ u, s.C.stalk (j u) = ⊤

lemma lift {j : U ⟶ X.X} [IsOpenImmersion j] (h : s.Avoids j) :
    ∃ j' : U ⟶ Y.X, IsOpenImmersion j' ∧ j' ≫ s.f = j ∧
      Set.range j' = s.f ⁻¹' Set.range j := by
  have := s.blow.isIso_restrict j.opensRange (by
    rintro _ ⟨u,rfl⟩ hu
    exact (mem_support_iff_stalk_ne_top _).mp hu (h u))
  let i := j.isoOpensRange.hom ≫ inv (s.f ∣_ j.opensRange)
  let W := s.f ⁻¹ᵁ j.opensRange
  refine ⟨i ≫ W.ι, inferInstance, ?_, ?_⟩
  · unfold i W
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      j.isoOpensRange_hom_ι]
  · change Set.range (W.ι ∘ i) = _
    rw [Set.range_comp, i.surjective.range_eq, Set.image_univ, W.range_ι]
    rfl

lemma wall_off (e : s.C.stalk (s.f y) = ⊤) (i : ℕ) :
    (Y.wall i).stalk y = ((X.wall i).comap s.f).stalk y := by
  rw [stalk_comap]
  exact (s.cross y).map_passive e i

lemma transform_off (e : s.C.stalk (s.f y) = ⊤) (I : X.X.IdealSheafData) :
    (s.transform I).stalk y = (I.comap s.f).stalk y := by
  rw [transform_stalk, stalk_comap]
  exact (s.move y).strict_passive e

end Step

lemma Step.free_iff (s : Step X Y) {H : Set ℕ} (h : X.n ∉ H) (y : Y.X) :
    Y.Free H y ↔ X.Free H (s.f y) ∧ s.C.stalk (s.f y) = ⊤ := by
  constructor
  · intro hy
    have e := hy _ h
    rw [s.exceptional_wall, Step.exceptional, stalk_comap, map_top_iff] at e
    refine ⟨fun i hi => ?_,e⟩
    have e' := hy _ hi
    rwa [s.wall_off e, stalk_comap, map_top_iff] at e'
  · rintro ⟨hx,e⟩ i hi
    rw [s.wall_off e, stalk_comap, map_top_iff]
    exact hx _ hi

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

structure Follows (s : Step X Y) (T' : Journey f V g Y) : Prop where
  avoids : s.Avoids T.j
  comm : T'.j ≫ s.f = T.j
  p : T'.p = s.f ≫ T.p

lemma step [IsQuasiProjective f] (s : Step X Y) (h : s.Avoids T.j) :
    ∃ T', T.Follows s T' := by
  obtain ⟨j,_,e,range⟩ := s.lift h
  have := T.qp
  have := s.blow.isProjective s.C.fg X.π
  let T' : Journey f V g Y := {
    p := s.f ≫ T.p
    «over» := by rw [Category.assoc, T.over, s.over]
    j := j
    comm := by rw [← Category.assoc, e, T.comm]
    interior := by rw [range, T.interior]; rfl
    ample := fun ha => by
      rw [range]
      exact (T.ample ha).blowup s.blow s.C.fg (by rintro _ ⟨u,rfl⟩; exact h u) }
  exact ⟨T',h,e,rfl⟩

namespace Follows

variable {T} {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T')

include q

lemma mem_iff (y : Y.X) :
    y ∈ Set.range T'.j ↔ s.f y ∈ Set.range T.j := by
  rw [T.interior, T'.interior, q.p]; rfl

lemma off {y : Y.X} (hy : y ∈ Set.range T'.j) :
    s.C.stalk (s.f y) = ⊤ := by
  obtain ⟨u,e⟩ := (q.mem_iff y).mp hy
  rw [← e]
  exact q.avoids u

lemma complete (h : T.Complete H) (hn : X.n ∉ H) : T'.Complete H := by
  intro y
  rw [s.free_iff hn, h, ← q.mem_iff]
  exact ⟨And.left,fun hy => ⟨hy,q.off hy⟩⟩

lemma transform (I : X.X.IdealSheafData) :
    (s.transform I).comap T'.j = I.comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.transform_off (q.off (Set.mem_range_self u))]

lemma wall (i : ℕ) :
    (Y.wall i).comap T'.j = (X.wall i).comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.wall_off (q.off (Set.mem_range_self u))]

end Follows

end Journey

namespace Journey

/-- For producing vertical resolutions when the initial immersion
is an open immersion into a smooth scheme. -/
lemma from_open [IsQuasiProjective f] (T : Journey f V g X)
    {I : X.X.IdealSheafData} (r : Run False X I)
    (inv : ∀ x, X.Free ∅ x ∧ I.stalk x = ⊤ ↔ x ∈ Set.range T.j) :
    Vertical f V g := by
  induction r with
  | finish h =>
    exact ⟨_, T, fun x =>
      (and_iff_left ((Scene.good_normal x).mp (h x))).symm.trans (inv x)⟩
  | @step X Y I s suit _ ih =>
    obtain ⟨T',q⟩ := T.step s fun u => suit.avoids _ (.inl
      (((inv _).mpr (Set.mem_range_self u)).2))
    apply ih T'
    intro y
    rw [s.free_iff (by simp)]
    by_cases e : s.C.stalk (s.f y) = ⊤
    · rw [and_iff_left e, s.transform_off e, stalk_comap, map_top_iff, inv, q.mem_iff]
    · exact iff_of_false (fun h => e h.1.2) (fun h => e (q.off h))

end Journey

lemma vertical_open (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : U ⟶ B) [IsOpenImmersion a] : Vertical f (Set.range a) a := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  let T : Journey f (Set.range a) a (Scene.trivialBorder f) := {
    p := 𝟙 B
    proj := inferInstanceAs (IsProjective (𝟙 B))
    op := inferInstanceAs (IsOpenImmersion a)
    «over» := Category.id_comp f
    j := a
    comm := Category.comp_id a
    interior := rfl
    ample := id }
  let I : B.IdealSheafData :=
    vanishingIdeal ⟨_, a.opensRange.isOpen.isClosed_compl⟩
  apply T.from_open ((Scene.trivialBorder f).run False I)
  intro x
  rw [Scene.free_empty, and_iff_right (Scene.bare_trivialBorder f x)]
  have h : x ∉ Set.range a ↔ I.stalk x ≠ ⊤ := mem_support_iff_stalk_ne_top I
  exact (not_iff_not.mp h).symm

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Extraction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a model at the first hit
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Journey

variable {W : Scheme.{0}} {a : W ⟶ B}

lemma extract (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i]
    {C : X.X.IdealSheafData} (h : X.Center ∅ C) (eq : C.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  have eq' : C.subschemeι.ker.comap T.j = i.ker := by rw [C.ker_subschemeι, eq]
  have le : C.subschemeι.ker ≤ (i ≫ T.j).ker := by
    rw [Hom.ker_comp, le_map_iff_comap_le, eq']
  let l := IsClosedImmersion.lift _ _ le
  have fac : l ≫ C.subschemeι = i ≫ T.j := IsClosedImmersion.lift_fac ..
  have sq := isPullback_of_isClosedImmersion _ _ _ _ fac.symm eq'
  have range : Set.range l = C.subschemeι ⁻¹' Set.range T.j := by
    rw [← Pullback.range_fst, ← sq.flip.isoPullback_inv_fst]
    change _ = Set.range (l ∘ sq.flip.isoPullback.inv)
    rw [Set.range_comp, sq.flip.isoPullback.inv.surjective.range_eq, Set.image_univ]
  have op : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have := IsProjective.of_isClosedImmersion C.subschemeι
  let q := C.subschemeι ≫ T.p
  have interior : Set.range l = q ⁻¹' V := by rw [range, T.interior]; rfl
  have ample : AmpleUnit V → AmpleUnit (Set.range l) := fun hv => by
    rw [range]; exact (T.ample hv).preimage _
  have «over» : q ≫ f = C.subschemeι ≫ X.π := by unfold q; rw [Category.assoc, T.over]
  have comm : l ≫ q = i ≫ a := by unfold q; rw [← Category.assoc, fac, Category.assoc, T.comm]
  let R : Journey f V (i ≫ a) h.scene := {
    p := q, proj := inferInstanceAs (IsProjective q), «over» := «over»
    j := l, op := op, comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun z => ?_⟩
  erw [Scene.free_empty, h.bare_scene, T.bare_iff hT]
  change _ ↔ z ∈ Set.range l
  rw [range]
  rfl

lemma first_hit [PreconnectedSpace U] [Smooth (a ≫ f)]
    (T : Journey f V a X) (hT : T.Complete ∅)
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (e : I.comap T.j = i.ker)
    (s : Step X Y) (h : s.Suitable False I)
    {w : W} (hw : s.C.stalk (T.j w) ≠ ⊤) :
    Vertical f V (i ≫ a) := by
  have bare (v) := (T.bare_iff hT _).mpr (Set.mem_range_self v)
  have empty : s.A = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
    have le := (s.center (T.j w)).wall_le hl
    exact hw (top_unique ((bare w l).ge.trans le))
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ f)
  apply T.extract hT i (empty ▸ s.center)
  refine eq_of_connected (w := w) i (by rwa [stalk_comap, Ne, map_top_iff]) ?_
  intro v hv
  rw [stalk_comap, Ne, map_top_iff] at hv
  rw [← e, stalk_comap, stalk_comap, h.shield _ hv (bare v) ?_]
  obtain ⟨c,hc⟩ := neat_ker (f := a ≫ f) i v
  refine ⟨c, clean_of_open (hy := (a ≫ f).smoothAt v) T.base ?_⟩
  rw [← stalk_comap, e]
  exact hc

lemma extract_run [ConnectedSpace U] [Smooth (a ≫ f)] [IsQuasiProjective f]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)]
    {I : X.X.IdealSheafData} (r : Run False X I)
    (T : Journey f V a X) (hT : T.Complete ∅)
    (e : I.comap T.j = i.ker) :
    Vertical f V (i ≫ a) := by
  induction r with
  | finish h =>
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact ((range_iff i _).mp (Set.mem_range_self u) (by
      rw [← e, stalk_comap, map_top_iff]
      exact (Scene.good_normal _).mp (h _))).elim
  | step s suit _ ih =>
    by_cases avoids : s.Avoids T.j
    · obtain ⟨T',q⟩ := T.step s avoids
      exact ih T' (q.complete hT (by simp)) ((q.transform _).trans e)
    · obtain ⟨w,ne⟩ := not_forall.mp avoids
      exact first_hit T hT i e s suit ne

end Journey

lemma vertical_connected {W : Scheme.{0}} [ConnectedSpace U]
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  obtain ⟨X,T,hT⟩ := vertical_open f a
  exact Journey.extract_run i (X.run False (i.ker.map T.j)) T hT (comap_map _ _)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Horizontal
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding horizontal labels
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

lemma Labels.follows (h : T.Labels D S e)
    {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T') :
    T'.Labels D S e where
  inj := h.inj
  lt i hi := by rw [s.next]; exact Nat.lt_succ_of_lt (h.lt i hi)
  label i hi := (q.wall _).trans (h.label i hi)
  complete := q.complete h.complete (by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq)

-- Next horizontal is already good on the interior.

lemma Labels.meets (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    Meets (X.border (T.j u)) ∅ (I.stalk (T.j u)) 1 := by
  refine meets_iff.mpr fun L hL _ => ?_
  have free := (h.complete _).mpr (Set.mem_range_self u)
  have ex (l : L) : l.val ∈ e '' S :=
    by_contra fun hn =>
      ((X.border _).mem_active.mp (hL l.property)) (free _ hn)
  choose a ha ea using ex
  let r : Option L → ι
    | none => b
    | some l => a l
  have inj : Function.Injective r := by
    have ne (l) : b ≠ a l := fun h => hb (h.symm ▸ ha l)
    rintro (_|l) (_|m) he
    · rfl
    · exact (ne m he).elim
    · exact (ne l he.symm).elim
    · exact congrArg some (Subtype.ext ((ea l).symm.trans ((congrArg e he).trans (ea m))))
  have := snc.smooth
  have hc := clean_snc (hx := (g ≫ f).smoothAt u) snc inj
  rw [iSup_option, show Nat.card (Option L) = 1 + L.card from by
    simp [Nat.card_eq_fintype_card, add_comm]] at hc
  change CleanAt (X.π.smoothAt (T.j u))
    (I.stalk (T.j u) ⊔ L.sup (fun l => (X.wall l).stalk (T.j u))) _
  apply clean_of_open T.base (hy := (g ≫ f).smoothAt u)
  rw [Ideal.map_sup, ← stalk_comap, eq, Finset.sup_eq_iSup, iSup_subtype', Ideal.map_iSup]
  have he (l : L) :
      ((X.wall l).stalk (T.j u)).map (T.j.mapOs u) = (D (a l)).stalk u := by
    rw [← ea l, ← stalk_comap, h.label _ (ha l)]
  rw [iSup_congr he]
  exact hc

lemma Labels.good (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b) (u : U) :
    X.Good True I (T.j u) := by
  have m := h.meets snc hb eq u
  obtain ⟨t,ht⟩ := m.clean.exists_generator
  exact .inr ⟨trivial,t,van_le.mp ht.le,ht.symm ▸ m⟩

open Filter Topology

lemma clean_eq {x : X.X} {J K : Ideals X} {c : ℕ}
    (hJ : Spread x J) (hK : Spread x K)
    (le : J x ≤ K x) (ne : K x ≠ ⊤) (hc : Clean (J x) c)
    (fr : ∃ᶠ y in 𝓝 x, K y ≠ ⊤ ∧ Clean (K y) c) :
    J x = K x := by
  refine le_antisymm le (by_contra fun hn => ?_)
  have le' := (((hc.neat.isPrime (proper_of_le le ne)).mul_le).mp
    (Ideal.quotBy_mul_le (J := K x))).resolve_right hn
  obtain ⟨y,⟨ny,cy⟩,ly,jy,ry⟩ := (fr.and_eventually
    ((hJ.eventually_le hK le).and
      ((hJ.clean hc).and ((hJ.quot hK).eventually_le hJ le')))).exists
  rw [jy.eq_of_le cy ly ny] at ry
  refine ny (top_unique (le_trans ?_ ry))
  exact Ideal.le_quotBy_iff.mpr Ideal.mul_le_right

lemma Labels.closure (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (good : ∀ x, X.Good True I x) :
    X.CanAdd ((D b).map T.j) := by
  let K := (D b).map T.j
  have eq' : K.comap T.j = D b := comap_map ..
  have le : I ≤ K := le_map_iff_comap_le.mpr eq.le
  intro x
  change Meets (X.border x) ∅ (K.stalk x) _
  by_cases nx : K.stalk x = ⊤
  · rw [nx]; exact meets_top
  obtain ⟨-,r,mr,meets⟩ := (good x).resolve_left (proper_of_le (stalk_mono le x) nx)
  obtain ⟨t,ht,rfl⟩ := Spread.extend_term r
  have cl : x ∈ _root_.closure (T.j '' ((D b).support : Set U)) := by
    have hx : x ∈ ((D b).map T.j).support := (mem_support_iff_stalk_ne_top K).mpr nx
    rw [support_map] at hx
    exact hx
  have e : van (t x) = K.stalk x := by
    apply clean_eq (Spread.principal ht) (Spread.stalk K)
      (van_le.mpr (stalk_mono le x mr)) nx meets.clean
    refine (mem_closure_iff_frequently.mp cl).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,(h.meets snc hb eq' u).clean⟩
    have ne' := (mem_support_iff_stalk_ne_top (D b)).mp hu
    rwa [← eq', stalk_comap, Ne, map_top_iff] at ne'
  rw [← e]
  exact meets

end Journey

namespace Journey.Labels

/-- The gentle principalization of the closure can be run away from the interior.
At the end the label extends as an additional wall. -/
lemma run [IsQuasiProjective f] (h : T.Labels D S e) (snc : (g ≫ f).SNC D)
    (hb : b ∉ S) (eq : I.comap T.j = D b)
    (r : Run True X I) :
    Horizontal f V g D (insert b S) := by
  induction r with
  | finish good =>
    exact h.add hb (h.closure snc hb eq good) (comap_map ..)
  | step s suit _ ih =>
    obtain ⟨_,q⟩ := T.step s (fun u => suit.avoids _ (h.good snc hb eq u))
    exact ih (h.follows q) ((q.transform _).trans eq)

end Journey.Labels

lemma Vertical.horizontal [IsQuasiProjective f] (v : Vertical f V g)
    (snc : (g ≫ f).SNC D) (S : Set ι) : Horizontal f V g D S := by
  have := snc.finite
  refine Set.Finite.induction_on S S.toFinite ?_ ?_
  · obtain ⟨X,T,hT⟩ := v
    exact ⟨X,T,fun _ => 0, Set.injOn_empty _, by simp, by simp, by rwa [Set.image_empty]⟩
  · rintro b S hb _ ⟨X,T,e,h⟩
    exact h.run snc hb (comap_map ..) (X.run True _)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Vertical
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertical models: assembling the connected components
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

open Limits

variable {ι : Type} [Finite ι]

attribute [local instance] sigma_open sigma_closed

namespace Vertical

lemma of_coproduct (Z : ι → Scene k)
    (π : (∐ fun i => (Z i).X) ⟶ Sp k) [Smooth π]
    (base : ∀ i, Sigma.ι _ i ≫ π = (Z i).π)
    (p : (∐ fun i => (Z i).X) ⟶ B) [IsProjective p] («over» : p ≫ f = π)
    (j : U ⟶ ∐ fun i => (Z i).X) [IsOpenImmersion j] (comm : j ≫ p = g)
    (interior : Set.range j = p ⁻¹' V)
    (ample : AmpleUnit V → AmpleUnit (Set.range j))
    (bare : ∀ i x, ((Z i).border x).Bare ↔ Sigma.ι (fun i => (Z i).X) i x ∈ Set.range j) :
    Vertical f V g := by
  let Y := fun i => (Z i).X
  have comp : CompactSpace (∐ Y :) := by
    have c (i) : CompactSpace (Y i) := (Z i).compact
    exact (sigmaMk Y).compactSpace
  obtain ⟨n,hn⟩ := (Set.finite_range fun i => (Z i).n).bddAbove
  choose w e using fun l => sigma_ideal (X := Y) fun i => (Z i).wall l
  have top (l i x) : (w l).stalk (Sigma.ι Y i x) = ⊤ ↔
      ((Z i).wall l).stalk x = ⊤ := by
    rw [← e, stalk_comap, map_top_iff]
  have past (y) (l) (hl : n ≤ l) : (w l).stalk y = ⊤ := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    exact (top l i x).mpr ((Z i).past x l ((hn (Set.mem_range_self i)).trans hl))
  have clean (y) (T : Finset ℕ) :
      CleanAt (π.smoothAt y) (T.sup fun l => (w l).stalk y) T.card := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply clean_of_open (base i) (hy := (Z i).π.smoothAt x)
    dsimp only [Y] at e ⊢
    simp_rw [Finset.sup_eq_iSup, Ideal.map_iSup, ← stalk_comap, e, ← Finset.sup_eq_iSup]
    exact (Z i).cleanAt x T
  let X : Scene k := {
    X := ∐ Y, π := π, n := n, wall := w, past := past, clean := clean }
  let R : Journey f V g X := {
    p := p, proj := inferInstanceAs (IsProjective p), «over» := «over», j := j
    op := inferInstanceAs (IsOpenImmersion j)
    comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun y => ?_⟩
  rw [Scene.free_empty]
  change (∀ l, (w l).stalk y = ⊤) ↔ y ∈ Set.range j
  obtain ⟨i,x,rfl⟩ := sigma_cover (X := Y) y
  exact (forall_congr' (fun l => top l i x)).trans (bare i x)

lemma sigma {W : ι → Scheme.{0}} {g : (∐ W) ⟶ B}
    (h : ∀ i, Vertical f V (Sigma.ι W i ≫ g)) :
    Vertical f V g := by
  choose Z R hR using h
  let Y := fun i => (Z i).X
  let p : (∐ Y) ⟶ B := Sigma.desc (fun i => (R i).p)
  let π : (∐ Y) ⟶ Sp k := Sigma.desc (fun i => (Z i).π)
  let j := Sigma.desc (fun i => (R i).j ≫ Sigma.ι Y i)
  have base (i) : Sigma.ι Y i ≫ π = (Z i).π := Sigma.ι_desc ..
  have po (i) : Sigma.ι Y i ≫ p = (R i).p := Sigma.ι_desc ..
  have jo (i) : Sigma.ι W i ≫ j = (R i).j ≫ Sigma.ι Y i := Sigma.ι_desc ..
  have localSmooth : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  have : Smooth π := IsZariskiLocalAtSource.sigmaDesc (P := @Smooth)
    (fun i => (Z i).smooth)
  have : IsProjective p :=
    (IsProjective.iff_clopen_cover p _ sigma_cover).mpr fun i => by
      rw [po]; exact (R i).proj
  have : IsOpenImmersion j := by
    apply isOpenImmersion_sigmaDesc
    intro i l ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne (congrArg Sigma.fst ((sigmaι_eq_iff Y i l _ _).mp e.symm))
  have «over» : p ≫ f = π :=
    Sigma.hom_ext _ _ fun i => by rw [← Category.assoc, po, base, (R i).over]
  have comm : j ≫ p = g :=
    Sigma.hom_ext _ _ fun i => by
      rw [← Category.assoc, jo, Category.assoc, po, (R i).comm]
  have range (i x) : Sigma.ι Y i x ∈ Set.range j ↔ x ∈ Set.range (R i).j := by
    constructor
    · rintro ⟨u,e⟩
      obtain ⟨l,v,rfl⟩ := sigma_cover u
      rw [← Hom.comp_apply, jo, Hom.comp_apply] at e
      cases (sigmaι_eq_iff ..).mp e
      exact Set.mem_range_self _
    · rintro ⟨u,rfl⟩
      rw [← Hom.comp_apply, ← jo, Hom.comp_apply]
      exact Set.mem_range_self _
  refine of_coproduct Z π base p «over» j comm ?_ ?_ ?_
  · apply Set.ext
    intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    change _ ↔ p (Sigma.ι Y i x) ∈ V
    rw [range, (R i).interior, ← Hom.comp_apply, po]
    rfl
  · intro hv
    refine sigma_ample (X := Y) fun i => ?_
    rw [show (Sigma.ι Y i) ⁻¹' Set.range j = _ from Set.ext (range i)]
    exact (R i).ample hv
  · exact fun i x => ((R i).bare_iff (hR i) x).trans (range i x).symm

end Vertical

lemma vertical {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  let u := i ≫ a ≫ f
  have := LocallyOfFiniteType.isLocallyNoetherian u
  have := QuasiCompact.compactSpace_of_compactSpace u
  have : AlgebraicGeometry.IsNoetherian U := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := U)
  let I := irreducibleComponents U
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have cl (c : I) := u.isClopen_component_of_smooth c.property
  let O (c : I) : U.Opens := ⟨_,(cl c).isOpen⟩
  let Z (c : I) : Scheme := O c
  let e : (∐ Z) ⟶ U := Sigma.desc (fun c => (O c).ι)
  have : IsIso e := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    constructor
    · apply isOpenImmersion_sigmaDesc
      intro c d ne
      apply Set.disjoint_left.mpr
      intro x (hx : x ∈ Set.range (O c).ι) (hd : x ∈ Set.range (O d).ι)
      rw [Opens.range_ι] at hx hd
      exact ne (Subtype.ext
        ((Scheme.connectedComponent_eq u.isDomain_os c.property hx).symm.trans
          (Scheme.connectedComponent_eq u.isDomain_os d.property hd)))
    · refine ⟨fun x => ?_⟩
      let c : I := ⟨_,irreducibleComponent_mem_irreducibleComponents x⟩
      let y : Z c := (⟨x,mem_irreducibleComponent⟩ : O c)
      refine ⟨Sigma.ι Z c y, (Hom.comp_apply (Sigma.ι Z c) e y).symm.trans ?_⟩
      exact congrArg (fun f : Z c ⟶ U => f y) (Sigma.ι_desc _ _)
  apply Vertical.of_iso e
  apply Vertical.sigma
  intro c
  have : IsClosedImmersion (O c).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Opens.range_ι]
    exact (cl c).isClosed
  have : Smooth (((O c).ι ≫ i) ≫ a ≫ f) := by
    rw [Category.assoc]; infer_instance
  have : ConnectedSpace (Z c) :=
    isConnected_iff_connectedSpace.mp c.property.1.isConnected
  rw [← Category.assoc, show Sigma.ι Z c ≫ e = _ from Sigma.ι_desc .., ← Category.assoc]
  exact vertical_connected f a ((O c).ι ≫ i)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Output
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read off a model
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {U B : Scheme.{0}} {f : B ⟶ Sp k} {g : U ⟶ B} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

lemma output {X : Scene k} {V : Set B}
    [IsQuasiProjective f] [Mono g] [Finite ι] (eq : g ≫ f = u)
    (T : Journey f V g X) {e : ι → ℕ} (h : T.Labels D Set.univ e) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves g f p ∧ M.Extends D ∧
      (AmpleUnit V → AmpleUnit (Set.range M.j)) := by
  let J := {i // i < X.n ∧ i ∉ e '' Set.univ}
  have : Finite J :=
    Finite.of_injective (fun i => (⟨i.val,i.property.1⟩ : Fin X.n))
      (fun i j he => Subtype.ext (congrArg Fin.val he))
  let H := X.wall ∘ e
  let A : J → X.X.IdealSheafData := X.wall ∘ Subtype.val
  let w : ι ⊕ J → ℕ := Sum.elim e Subtype.val
  have snc : X.π.SNC (Sum.elim H A) := by
    have inj : Function.Injective w := by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (h.inj trivial trivial he)
      · exact (j.property.2 ⟨i,trivial,he⟩).elim
      · exact (i.property.2 ⟨j,trivial,he.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    rw [show Sum.elim H A = X.wall ∘ w from funext fun i => by cases i <;> rfl]
    exact X.snc inj
  obtain ⟨n,E,_,snc',ir,split⟩ := snc.split_right
  have vs : X.π.SNC E := snc'.restrict Sum.inr_injective
  have range (x) : x ∈ Set.range T.j ↔ ∀ i, x ∉ (E i).support := by
    rw [← split.forall_notMem, ← h.complete]
    simp only [mem_support_iff_stalk_ne_top, not_not]
    refine ⟨fun hx i => hx i i.property.2, fun hx i hi => ?_⟩
    rcases lt_or_ge i X.n with lt|le
    · exact hx ⟨i,lt,hi⟩
    · exact X.past x i le
  have dense : DenseRange T.j := by
    refine (isCartier_prod (s := Finset.univ) (fun i _ => vs.isCartier i)).dense_compl.mono ?_
    exact fun x hx => (range x).mpr fun i hi =>
        hx (mem_support_prod.mpr ⟨i,Finset.mem_univ i,hi⟩)
  let M : Model u := {
    Y := X.X, π := X.π, quasiProjective := T.qp
    j := T.j, «over» := T.base.trans eq, dense := dense
    n := n, V := E, snc := vs, irreducible := ir, range := range }
  refine ⟨M,T.p,?_,⟨H,fun i => h.label i trivial,snc'⟩,T.ample⟩
  let p : M.Y ⟶ B := T.p
  have : IsProjective p := T.proj
  apply M.resolves_of (p := p) T.over T.comm
  change T.p ⁻¹' Set.range g ⊆ Set.range T.j
  rw [T.interior]
  refine Set.preimage_mono ?_
  rintro _ ⟨x,rfl⟩
  have hx := Set.ext_iff.mp T.interior (T.j x)
  rw [Set.mem_preimage, ← Hom.comp_apply, T.comm] at hx
  exact hx.mp (Set.mem_range_self _)

/-- Flexible form with a chosen smooth ambient and interior chart. -/
theorem embedded {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i]
    (eq : (i ≫ a) ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves (i ≫ a) f p ∧ M.Extends D ∧
      (AmpleUnit (Set.range a) → AmpleUnit (Set.range M.j)) := by
  subst u
  have : Smooth (i ≫ a ≫ f) := by rw [← Category.assoc]; exact snc.smooth
  obtain ⟨_,T,_,h⟩ := (vertical f a i).horizontal snc Set.univ
  have := snc.finite
  exact output rfl T h

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Main
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of resolution and SNC compactification
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Limits

variable {U X B : Scheme.{0}} {f : X ⟶ Sp k} {g : U ⟶ X} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

lemma in_smooth (f : X ⟶ Sp k) [Smooth f] [IsQuasiProjective f]
    (g : U ⟶ X) [IsImmersion g] (eq : g ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨_,i,a,_,_,rfl⟩ := (IsImmersion.isImmersion_iff_exists (f := g)).mp inferInstance
  obtain ⟨M,p,r,h,_⟩ := embedded f a i eq snc
  exact ⟨M,p,r,h⟩

lemma using_ambient [IsImmersion g] (snc : (g ≫ f).SNC D)
    (b : B ⟶ Sp k) [Smooth b] [IsQuasiProjective b]
    (i : X ⟶ B) [IsClosedImmersion i] (e : i ≫ b = f) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨M,q,r,h⟩ := in_smooth b (g ≫ i) (by rw [Category.assoc, e]) snc
  have := Smooth.isReduced M.π
  have : IsDominant M.j := ⟨M.dense⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant M.j
  have le : i.ker ≤ q.ker := by
    have eq : (g ≫ i).ker = q.ker := by
      rw [← r.comm, Hom.ker_comp, M.j.ker_eq_bot, IdealSheafData.map_bot]
    rw [← eq, Hom.ker_comp, ← IdealSheafData.map_bot]
    exact map_mono i bot_le
  let p := IsClosedImmersion.lift i q le
  have fac : p ≫ i = q := IsClosedImmersion.lift_fac ..
  have := IsProjective.of_isClosedImmersion i
  have : IsProjective p := by rw [← IsProjective.comp_iff p i, fac]; exact r.projective
  refine ⟨M,p,M.resolves_of ?_ ?_ ?_,h⟩
  · exact (congrArg (p ≫ ·) e.symm).trans (by rw [← Category.assoc, fac, r.over])
  · rw [← cancel_mono i, Category.assoc, fac, r.comm]
  · rw [← r.preimage, ← fac]
    rintro y ⟨x,hx⟩
    exact ⟨x,congrArg i hx⟩

open scoped AlgebraicGeometry

attribute [local instance] smooth_p

theorem resolveExt_proof [IsImmersion g] [IsQuasiProjective f] (snc : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨σ,_,l,hl⟩ := IsQuasiProjective.embedding (f := f)
  obtain ⟨B,i,a,_,_,eq⟩ := IsImmersion.isImmersion_iff_exists.mp hl
  have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Sp k ⨯ PSpace σ ⟶ Sp k)
  have := IsQuasiProjective.of_isImmersion a
  exact using_ambient snc (a ≫ prod.fst) i (by rw [← Category.assoc, eq, prod.lift_fst])

theorem compactifyExt_proof [IsQuasiProjective u] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D := by
  obtain ⟨_,_,l,_⟩ := IsQuasiProjective.embedding (f := u)
  obtain ⟨M,_,r,h⟩ := in_smooth prod.fst (prod.lift u l) (prod.lift_fst ..) snc
  exact ⟨M,r.projective_comp inferInstance,h⟩

open LineBundle

omit [CharZero k] in
lemma hyperplane (M : Model u) [IsProjective M.π]
    (ha : M.Y.AmpleUnit (Set.range M.j)) : M.Hyperplane := by
  obtain ⟨L,t,hL,ht,hu⟩ := ha
  obtain ⟨d,hd,v⟩ := hL.exists_isVeryAmple M.π
  obtain ⟨σ,_,s,h,_⟩ := isVeryAmple_iff.mp v
  let s' : Option σ → M.Y.Raw
    | none => t ^ d
    | some i => s i
  have g : (L ^ d).Generates s' := by
    constructor
    · rintro (_|i)
      · exact ht.pow d
      · exact h.reg i
    · intro y
      obtain ⟨i,hi⟩ := h.exists_isUnit y
      exact ⟨some i,hi⟩
  refine ⟨_,inferInstance,g.hom,none,?_,fun y => (g.hasCoords.mem_chart _ y).trans
    ((isUnit_pow_iff hd.ne').trans (hu y))⟩
  have := IsProjective.isProper M.π
  rw [IsClosedImmersion.iff_isProper_and_mono, ← IsProper.comp_iff (g := prod.fst),
    prod.lift_fst]
  refine ⟨inferInstance,⟨?_⟩⟩
  intro Z a b e
  have e' := congrArg (· ≫ prod.snd) e
  have e'' := congrArg (· ≫ prod.fst) e
  simp only [Category.assoc, prod.lift_snd, prod.lift_fst] at e' e''
  rw [← cancel_mono (prod.lift M.π h.hom)]
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst]
  · simp only [Category.assoc, prod.lift_snd]
    rw [(h.hasCoords.comp a).eq_iff_cross (h.hasCoords.comp b)]
    rw [(g.hasCoords.comp a).eq_iff_cross (g.hasCoords.comp b)] at e'
    exact fun i j => e' (some i) (some j)

theorem compactifyAffineExt_proof [IsAffine U] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D := by
  classical
  have := snc.smooth
  obtain ⟨σ,_,l,hl,_⟩ := exists_isClosedImmersion_affineSpace u
  -- As for quasi-projectivity of affine space.
  let i : Option σ := none
  let e : { j // j ≠ i } ≃ σ := (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e (Sp k)) := by
    refine ⟨AffineSpace.reindex e.symm _, ?_, ?_⟩
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e.symm)) (TypeCat.ofHom (⇑e)) (Sp k)).symm.trans
        ((congrArg (fun f : σ → σ => AffineSpace.reindex f (Sp k))
          (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id (Sp k)))
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e)) (TypeCat.ofHom (⇑e.symm)) (Sp k)).symm.trans
        ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f (Sp k))
          (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id (Sp k)))
  obtain ⟨M,_,r,h,ha⟩ := embedded prod.fst (PSpace.ofAffine (Sp k) i)
      (l ≫ AffineSpace.reindex e (Sp k)) (by simp [hl]) snc
  have hp := r.projective_comp inferInstance
  exact ⟨M,hp,hyperplane M (ha (ample_chart (Sp k) i)),h⟩

/-- Resolution in characteristic zero and SNC compactification.
See `Spec.lean` for the statements. -/
theorem assemblyStep : Resolution where
  resolve _ _ _ _ h := by
    obtain ⟨M,p,r,_⟩ := resolveExt_proof (empty_snc h)
    exact ⟨M,p,r⟩
  compactify _ _ h := by
    obtain ⟨M,hp,_⟩ := compactifyExt_proof (empty_snc h)
    exact ⟨M,hp⟩
  compactifyAffine _ _ h := by
    obtain ⟨M,hp,ha,_⟩ := compactifyAffineExt_proof (empty_snc h)
    exact ⟨M,hp,ha⟩
  resolveExt _ _ _ _ _ _ := resolveExt_proof
  compactifyExt _ _ _ _ := compactifyExt_proof
  compactifyAffineExt _ _ _ _ := compactifyAffineExt_proof

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MumfordTate_A_Boundary
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary

open AlgebraicGeometry Scheme IdealSheafData Scheme.Hom

universe u

variable {X : Scheme.{u}}
    {k : Type u} [Field k]
    {f : X ⟶ Sp k}
    {ι : Type*} [Fintype ι] {D : ι → X.IdealSheafData}

variable [CompactSpace X]

lemma prod_unfold (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧
      (∏ i, D i) = ∏ j, E j := by
  classical
  obtain ⟨n, E, p, hs, hir, hspl⟩ := h.split
  refine ⟨n, E, hs, hir, ?_⟩
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.prod_congr rfl (fun i _ => hspl.prod i _ (by simp))

open IsLocalRing

omit [CompactSpace X] in
lemma snc_iff_jets [PerfectField k] [Smooth f] :
    f.SNC D ↔
    ∀ x : X, ∃ z : active x D → maximalIdeal (X.Os x),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(z i).val} := by
  constructor
  · intro h x
    obtain ⟨z,hz,he⟩ := h.coord x
    have hx (i) := ((mem_support_iff_stalk_le _).mp i.property)
      ((he i).ge (Ideal.subset_span rfl))
    exact ⟨fun i => ⟨_,hx i⟩, ((f.smoothAt x).coord_iff_jet _).mp hz, he⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian f
    refine ⟨inferInstance, inferInstance, fun i => fg (D i), fun x => ?_⟩
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨_, ((f.smoothAt x).coord_iff_jet z).mpr hz, he⟩

end OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_SmoothCharts
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Geo.SmoothID

open Scheme Scheme.Hom IdealSheafData

universe u
variable {X S : Scheme.{u}} {ι : Type u} {k : Type u} [Field k]

section

variable {f : X ⟶ Sp k}

open MumfordTate.A.Boundary

lemma local_of_labels {κ : Type*} [Fintype κ] [PerfectField k]
    {D : κ → X.IdealSheafData} (h : f.SNC D) :
    localParameters (∏ i, D i) := by
  classical
  have := h.smooth
  intro x
  obtain ⟨z,hz,he⟩ := snc_iff_jets.mp h x
  let e := (Fintype.equivFin (active x D)).symm
  refine ⟨_, z ∘ e, hz.comp e e.injective, ?_⟩
  exact stalk_aux e (fun i => he (e i))

/-- The labelled presentations give exactly the ideals satisfying
the local criterion; Fin labels suffice. -/
theorem local_iff_labels [CompactSpace X] [PerfectField k]
    (f : X ⟶ Sp k) [Smooth f] (I : X.IdealSheafData) :
    localParameters I ↔
    ∃ (n : ℕ) (D : Fin n → X.IdealSheafData), f.SNC D ∧ I = ∏ i, D i := by
  refine ⟨fun h => ?_, ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsNoetherian X := {}
    have : Fintype (Peaks I) := (finite_peaks I.support).fintype
    choose n z hz he using h
    choose e g using (fun x =>
      have := f.isRegularLocalRing x
      branches I x (hz x) (he x))
    have hs : f.SNC (pieces I) := by
      refine snc_iff_jets.mpr fun x => ⟨z x ∘ (e x).symm,
        (hz x).comp _ (e x).symm.injective, ?_⟩
      exact (e x).surjective.forall.mpr (fun i => by simpa using g x i)
    obtain ⟨m,D,hD,-,eq⟩ := prod_unfold hs
    refine ⟨m,D,hD,Eq.trans (ext_stalk ?_) eq⟩
    exact fun x => (he x).trans (stalk_aux _ (g x)).symm
  · rintro ⟨_,_,hs,rfl⟩
    exact local_of_labels hs

end

end OAI.NumberTheory.Transcendence.Geo.SmoothID
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

/-! ## Public summary coordinates -/

variable (s : Scale)

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
/-- The compression error allows paying for all profiles. -/
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (@Nat.le_trans (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.quota s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 12)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.volume s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.quota s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.card_le (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A)) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.key s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.data s A)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.key_fast s (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup s A) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.data s A))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s)
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 960) (instOfNatNat (nat_lit 960))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (Nat.card (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.card_le (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet s A)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.packetCodec s A) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.packet_fast s A)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 12)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.volume s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 12)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 12))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 12)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.volume s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s
    (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.recutIndex) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.recutIndex) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

lemma UnitAt.eventually {c : X} {a : K} (ha : UnitAt c a) :
    ∀ᶠ z in 𝓝 c, UnitAt z a := by
  obtain ⟨u, hu, hu'⟩ := ha
  exact hu.eventually.mono (fun _ hz => ⟨u, hz, hu'⟩)

lemma generic_frame (L : X.Line) (s : K) (hs : s ≠ 0) :
    ∃ u : X.Rawˣ, L.RegAt η u.val ∧ X.atGen u = s := by
  obtain ⟨g, hg, e⟩ := L.sheets.exists_regAt s
  change L.RegAt η g at hg
  have hu : IsUnit (g η) := e.symm ▸ isUnit_iff_ne_zero.mpr hs
  exact ⟨_, hg.unitize hu, (LineBundle.unitize_apply hu).trans e⟩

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

lemma det_ne_zero (a : T.A) : T.b.det (fun i => dlog ℚ (T.f a i)) ≠ 0 := by
  rw [← (T.ratio a).2]
  exact ((T.refFrame⁻¹ * T.frame a).isUnit.map X.atGen).ne_zero

end Atlas

open TopologicalSpace

lemma fin_cover {X : Type} [TopologicalSpace X] [NoetherianSpace X] (D : Set X)
    (P Q : X → X → Prop)
    (hP : ∀ c, ∀ᶠ z in 𝓝 c, P c z)
    (hQ : ∀ c ∉ D, ∀ᶠ z in 𝓝 c, Q c z) :
    ∃ s : Finset X, ∀ z, ∃ c ∈ s, P c z ∧ (z ∉ D → Q c z) := by
  classical
  obtain ⟨s, -, hs⟩ := (NoetherianSpace.isCompact D).elim_nhds_subcover
    (fun c => {z | P c z}) (fun c _ => hP c)
  obtain ⟨t, -, ht⟩ := (NoetherianSpace.isCompact Dᶜ).elim_nhds_subcover
    (fun c => {z | P c z ∧ Q c z}) (fun c hc => (hP c).and (hQ c hc))
  refine ⟨s ∪ t, fun z => ?_⟩
  by_cases h : z ∈ D
  · obtain ⟨c, hc, hP⟩ := Set.mem_iUnion₂.mp (hs h)
    exact ⟨c, Finset.mem_union_left _ hc, hP, fun hn => (hn h).elim⟩
  · obtain ⟨c, hc, hPQ⟩ := Set.mem_iUnion₂.mp (ht h)
    exact ⟨c, Finset.mem_union_right _ hc, hPQ.1, fun _ => hPQ.2⟩

lemma atlas_of_relative [NoetherianSpace X] {L : X.Line} {D : Set X}
    {k : Type} [Field k] [NumberField k] [Algebra k K]
    (n : ℕ) (b : Module.Basis (Fin n) K Ω[K⁄k]) (s : K) (hs : s ≠ 0)
    (h : ∀ c : X, ∃ (f : Fin n → K) (u : X.Rawˣ),
      (∀ i, f i ≠ 0) ∧ L.RegAt c u.val ∧
      X.atGen u = s * b.det (fun i => dlog k (f i)) ∧
      (c ∉ D → ∀ i, UnitAt c (f i))) :
    Nonempty (Atlas L D) := by
  obtain ⟨b', hb'⟩ := rat_dlog_change b
  obtain ⟨ν, hν, hν'⟩ := generic_frame L s hs
  choose f u hn hr hu hf using h
  obtain ⟨S, hS⟩ := fin_cover D (fun c z => L.RegAt z (u c).val) (fun c z => ∀ i, UnitAt z (f c i))
    (fun c => (hr c).eventually)
    (fun c hc => eventually_all.mpr (fun i => (hf c hc i).eventually))
  refine ⟨⟨n, b', ν, S, fun c => f c, fun c => hn c, fun c => u c, fun c => ⟨?_, ?_⟩, ?_⟩⟩
  · apply hν.frame_iff'.mp
    exact ((hr c.val).eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  · rw [hb', map_mul, hu, ← hν']
    exact Units.inv_mul_cancel_left (Units.map X.atGen.toMonoidHom ν) _
  · intro z
    obtain ⟨c, hc, h⟩ := hS z
    exact ⟨⟨c, hc⟩, h⟩

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_Existence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of projective resolutions, with boundary

`exists_resolves` is used throughout (including A to handle nonprojective
proper varieties). Use the Chow lemma projective modification from
`Transcendence.Deep.PBC`, followed by two applications of
`Transcendence.Geo` resolution in characteristic zero: first to obtain
a smooth projective model, then again to resolve the inverse image of D
(using its open complement as input). Doing this in two steps gives SNC even for boundaries of
arbitrary codimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {k : Type} [Field k]

variable [CharZero k]

lemma modification (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π] (U : X.Opens)
    (hd : Dense (U : Set X)) (hs : Smooth (U.ι ≫ π)) :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p ∧
      U ≤ isoLocus p ∧ Smooth (p ≫ π) ∧ SNC (p ≫ π) (p ⁻¹' (U : Set X)ᶜ) := by
  have := IsProjective.isQuasiProjective π
  have := Resolution.assemblyStep
  have := integral_of_denseOpen U hd
  obtain ⟨M, p, hp⟩ := Resolution.resolve U.ι π hs
  have : IsDominant M.j := ⟨M.dense⟩
  have := Smooth.isReduced M.π
  have := irreducibleSpace_of_isDominant M.j
  refine ⟨M.Y, p, isIntegral_of_irreducibleSpace_of_isReduced _, ?_⟩
  have hproj : IsProjective M.π := hp.projective_comp inferInstance
  have : IsProper (p ≫ π) := hp.over.symm ▸ IsProjective.isProper M.π
  have := IsSeparated.of_comp p π
  rw [hp.over]
  refine ⟨hproj, ⟨_, M.j, inferInstance, inferInstance, ?_⟩,
    ?_, inferInstance, _, M.V, M.snc, ?_⟩
  · rw [hp.comm, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩
  · exact fun _ hx => range_subset_isoLocus_of_dominant_section hp.comm
      (U.range_ι.symm.subset hx)
  · intro y
    rw [Set.preimage_compl, ← U.range_ι, hp.preimage, Set.mem_compl_iff, M.range]
    simp

attribute [local instance] IsProjective.isProper

/-- For projective X, we may also require that the resolution is isomorphic over
the smooth locus off D. -/
theorem exists_resolves_projective (π : X ⟶ Sp k) [IsIntegral X] [IsProjective π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩)) := by
  have := IsProjective.isProper π
  have hs : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq π.smoothLocus.ι π]
    exact top_unique fun x _ => x.2
  obtain ⟨Y, p, _, _, hb, hi, _, -⟩ :=
    modification π _ π.dense_smoothLocus_of_perfectField hs
  have := hb.isDominant
  let U : Y.Opens := ⟨_, hD.isOpen_compl.preimage p.continuous⟩
  have hd : Dense (U : Set Y) :=
    U.isOpen.dense (p.denseRange.exists_mem_open hD.isOpen_compl (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hZ, hq, hb', hi', -, hn⟩ :=
    modification (p ≫ π) U hd inferInstance
  refine ⟨Z, q ≫ p, ⟨hZ, (Category.assoc q p π).symm ▸ hq, hb'.comp hb, ?_⟩, ?_⟩
  · rw [Category.assoc]
    rwa [show (U : Set Y) = (p ⁻¹' D)ᶜ from rfl, compl_compl] at hn
  · let W := π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩
    have : IsIso (p ∣_ W) := isIso_restrict_iff.mpr (inf_le_left.trans hi)
    have : IsIso (q ∣_ p ⁻¹ᵁ W) := isIso_restrict_iff.mpr (fun _ hx => hi' hx.2)
    change IsIso ((q ≫ p) ∣_ W)
    rw [morphismRestrict_comp]
    exact inferInstanceAs (IsIso (q ∣_ p ⁻¹ᵁ W ≫ p ∣_ W))

theorem exists_resolves (π : X ⟶ Sp k) [IsIntegral X] [IsProper π]
    {D : Set X} (hD : IsClosed D) (hD' : D ≠ Set.univ) :
    ∃ (Y : Scheme) (f : Y ⟶ X), Resolves π D f := by
  obtain ⟨Y, p, _, _, hb⟩ := chow π
  have := hb.isDominant
  have hd : p ⁻¹' D ≠ Set.univ :=
    Set.nonempty_compl.mp (p.denseRange.exists_mem_open hD.isOpen_compl
      (Set.nonempty_compl.mpr hD'))
  obtain ⟨Z, q, hq, -⟩ :=
    exists_resolves_projective (p ≫ π) (hD.preimage p.continuous) hd
  refine ⟨Z, q ≫ p, hq.integral, (Category.assoc q p π).symm ▸ hq.projective,
    hq.birat.comp hb, ?_⟩
  rw [Category.assoc]
  exact hq.snc

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_ResolutionCriteria
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two checks on the meaning of resolution-related terminology

* For separated morphisms locally of finite type between integral schemes,
  `Birat` (defined by identifying dense opens) is equivalent to dominance
  plus isomorphism on function fields.
* Resolutions of a closed subvariety as used in Theorem B are independent of
  its presentation (closed immersion from an integral scheme with given image).
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

section

variable [IsIntegral X] [IsIntegral Y] {f : X ⟶ Y} [IsDominant f]

lemma Birat.bijective_mapFn (h : Birat f) : Function.Bijective f.mapFn := by
  refine ⟨f.mapFn.injective, fun x ↦ ?_⟩
  obtain ⟨U, i, _, _, _, _⟩ := h
  have : Nonempty U := i.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨s, -, hs⟩ := U.exists_regAt (x := genericPoint U) (i.mapFn x)
  obtain ⟨t, rfl⟩ := (i ≫ f).rawMap_surjective s
  change U.atGen ((i ≫ f).rawMap t) = i.mapFn x at hs
  rw [Scheme.Hom.atGen_rawMap, Scheme.Hom.mapFn_comp] at hs
  exact ⟨Y.atGen t, i.mapFn.injective hs⟩

end

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_RationalSections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections of line bundles

On an integral scheme `X`, with a line `L` in Transcendence's model (stalkwise
framing), rational sections are simply elements of `X.Fn` (taken in the
given framing at the generic point).

`L.coeff x` computes change of frame from the generic point to x.
-/

section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} [IsIntegral X] (L : X.Line)

/-- Change-of-frame coefficient from the generic point to x. A rational section f
represented in the generic framing is represented in the framing of the stalk at x
by `L.coeff x * f`. -/
def coeff (x : X) : X.Fn :=
  let u := (L.exists_frame' x).choose.val
  X.toFn x (u x) / X.atGen u

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : SNC f D) : SNC g (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.baseChange sq, supports_comap hD p⟩

open CategoryTheory.Limits

lemma NC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : NC f D) : NC g (p ⁻¹' D) := by
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  refine ⟨_, pullback.snd i p, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [preimage_eq]
  exact hs.baseChange ((IsPullback.of_hasPullback i p).paste_vert sq)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma boundaryIdeal_preimage [IsReduced S] [IsReduced T] (hs : f.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support)
    (ht : g.SNC fun i => (I i).comap p) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := hs.finite
  let := Fintype.ofFinite ι
  rw [boundaryIdeal_eq_prod ht (supports_comap hD p), boundaryIdeal_eq_prod hs hD, comap_prod]

namespace SNC

variable [IsReduced S]

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : SNC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact boundaryIdeal_preimage hs hD (hs.baseChange sq)

end SNC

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

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : NC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  apply ext_stalk
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  have sq' := (IsPullback.of_hasPullback i p).paste_vert sq
  apply ideal_map_injective (pullback.snd i p) z
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap,
    ← comap_comp, ← pullback.condition, comap_comp, ← boundaryIdeal_comap,
    ← hs.boundaryIdeal_baseChange sq']
  have e' : pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
    change (pullback.snd i p ≫ p) ⁻¹' D = _
    rw [← pullback.condition]
    rfl
  rw [e']

end NC

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

open KaehlerDifferential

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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_AffineChart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

lemma SNC.zariskiLocallyCrossing [IsReduced S] (h : SNC f D) :
    ZariskiLocallyCrossing f D := by
  intro x
  obtain ⟨z, hz⟩ := h.exists_logChart x rfl
  obtain ⟨U, hx, a, ha, _⟩ := hz.exists_crossingChart h.isClosed h.isCartier
  exact ⟨U, hx, _, a, _, ha⟩

theorem nc_iff_etaleLocallyCrossing [IsReduced S] :
    NC f D ↔ EtaleLocallyCrossing f D := by
  refine ⟨?_, EtaleLocallyCrossing.nc⟩
  intro h x
  obtain ⟨_, p, _, ⟨y, rfl⟩, hs⟩ := h x
  obtain ⟨U, hy, ha⟩ := hs.zariskiLocallyCrossing y
  refine ⟨_, U.ι ≫ p, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc]
  exact ha

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cotangent bundle -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

abbrev family (f : X ⟶ S) : LogFam (units S) :=
  ⟨_, unitsMap f⟩

variable {x : X} {ι : Type*} {z : ι → X.Os x}

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

abbrev familyMap (w : p ≫ f = g ≫ q) : (family g).Map (family f) (unitsMap q) :=
  ⟨unitsMap p, toUnits_ext w⟩

end

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CrossingsDescent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent of geometric normal crossings

X of finite type. Given NC over an algebraic field extension K in characteristic zero,
obtain crossing charts simultaneously étale over X_K and over affine space. Encode each
(small) chart as a single finitely presented scheme over the product. Descend to a finite
subextension via approximation. Composing with the projections gives a chart
over the original field: étaleness descends along the field extension then
composes with étaleness of finite subextensions, and the boundary identification
can be checked upstairs by surjectivity.
-/

noncomputable section


namespace OAI.NumberTheory.Vojta.Geometry

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence.Spread

namespace NCDescent

variable {S T : Scheme.{0}}
variable {B Y : Scheme.{0}}

variable {k K : Type} [Field k] [Field K]

lemma field_fpqc (f : Sp K ⟶ Sp k) : fpqc f :=
  ⟨⟨⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩, inferInstance⟩,
    inferInstance⟩

variable [Algebra k K] [CharZero k] [Algebra.IsAlgebraic k K]

lemma descent (b : B ⟶ Sp k) [IsFP b] (y : Y ⟶ Sp K) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ Sp.map (algebraMap k K)) :
    Nonempty (Data b (Sp.map (algebraMap k K)) y g) := by
  classical
  let U := (RingTower.alg k K).spec
  let F (i : Finset K) := IntermediateField.adjoin k (i : Set K)
  let s : ∀ i, U.obj i ⟶ Sp k :=
    WithTop.recTopCoe (Sp.map (algebraMap k K)) (fun i => Sp.map (algebraMap k (F i)))
  have : @IsFP _ (U.obj ⊤) y := ‹IsFP y›
  refine descent_tower U s ?_ ?_ ?_ b y g e
  · intro i j h
    change U.map h ≫ s i = s j ≫ 𝟙 _
    rw [Category.comp_id]
    cases i with
    | top =>
      obtain rfl := top_unique h
      rw [U.map_refl, Category.id_comp]
    | coe i =>
      cases j with
      | top => exact (Sp.map_comp (F i).val.toRingHom _).symm
      | coe j =>
        have hij : F i ≤ F j := IntermediateField.adjoin.mono k _ _
          (show i ≤ j from WithTop.coe_le_coe.mp h)
        exact (Sp.map_comp (IntermediateField.inclusion hij).toRingHom (algebraMap k (F i))).symm
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    change Etale (Sp.map (algebraMap k (F i)))
    have := RingTower.finite_alg k K i
    have h : Algebra.Etale k (F i) := .mk (Algebra.FormallyEtale.of_isSeparable k (F i))
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h)
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact field_fpqc (k := F i) (K := K) _

variable {X XK : Scheme.{0}}

lemma local_descent
    {π : X ⟶ Sp k} [IsFP π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K)))
    (D : Set X) (h : Y ⟶ XK) [Etale h] [IsAffine Y]
    {ι : Type} (a : Y ⟶ 𝔸(ι; Sp K)) (J : Set ι)
    (c : CrossingChart (h ≫ πK) (h ⁻¹' (q ⁻¹' D)) a J) (y : Y) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ X), Etale p ∧ q (h y) ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' D) := by
  have := c.finite
  have := c.etale
  let P := 𝔸(ι; Sp k) ↘ Sp k
  let s := Sp.map (algebraMap k K)
  let A := AffineSpace.map ι s
  have comm : (h ≫ q) ≫ π = (a ≫ A) ≫ P := by
    have e : A ≫ P = _ := AffineSpace.map_over s
    rw [Category.assoc, sq.w, Category.assoc, e, ← Category.assoc a, c.over, Category.assoc]
  have : IsFP P := ⟨⟩
  have : IsFP (h ≫ πK) := by rw [← c.over]; exact ⟨⟩
  obtain ⟨d⟩ := descent (pullback.fst π P ≫ π) (h ≫ πK) (pullback.lift _ _ comm)
    (by rw [pullback.lift_fst_assoc, Category.assoc, sq.w, Category.assoc])
  let p := d.f ≫ pullback.fst _ _
  let v := d.f ≫ pullback.snd _ _
  have hp : p ≫ π = d.z ≫ d.i := (Category.assoc ..).trans d.comm
  have hv : v ≫ P = d.z ≫ d.i := by
    unfold v; rw [Category.assoc, ← pullback.condition, d.comm]
  have pp : d.a ≫ p = h ≫ q := by
    dsimp [p]; rw [← Category.assoc, d.model, pullback.lift_fst]
  have vv : d.a ≫ v = a ≫ A := by
    dsimp [v]; rw [← Category.assoc, d.model, pullback.lift_snd]
  refine ⟨_, p, d.etale_map sq h rfl p pp hp,
    ⟨d.a y, congrArg (fun f => f y) pp⟩, ?_⟩
  apply CrossingChart.snc (a := v) (J := J)
  refine ⟨c.finite,
    d.etale_map (AffineSpace.isPullback_map _) a c.over v vv hv, hv.trans hp.symm, ?_⟩
  have fa : fpqc d.a := MorphismProperty.of_isPullback d.sq.flip d.flat
  intro z
  obtain ⟨t, rfl⟩ := fa.1.1.1 z
  have vvt : v (d.a t) = A (a t) := congrArg (fun f => f t) vv
  change (d.a ≫ p) t ∈ D ↔ _
  rw [pp, vvt]
  refine (c.mem_iff t).trans (exists_congr fun i => and_congr_right fun _ => not_congr ?_)
  rw [← AffineSpace.map_appTop_coord s i, ← Scheme.Hom.preimage_basicOpen_top]
  rfl

end NCDescent

open NCDescent

theorem nc_iff_baseChange
    {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Algebra.IsAlgebraic k K] {X XK : Scheme.{0}} {π : X ⟶ Sp k}
    [QuasiCompact π] [LocallyOfFiniteType π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K))) (D : Set X) :
    NC π D ↔ NC πK (q ⁻¹' D) := by
  refine ⟨NC.baseChange sq, fun h x => ?_⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsFP π := ⟨⟩
  have fq : fpqc q := MorphismProperty.of_isPullback sq.flip (field_fpqc _)
  obtain ⟨t, rfl⟩ := fq.1.1.1 x
  obtain ⟨Y, p, _, ⟨y, rfl⟩, ι, a, J, c⟩ := nc_iff_etaleLocallyCrossing.mp h t
  obtain ⟨U, aff, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine U.toScheme := aff
  exact local_descent sq D (U.ι ≫ p) (U.ι ≫ a) J
    (by rw [Category.assoc]; exact c.precomp _) ⟨y, hy⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SmoothDifferentials
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact sequence of smooth differentials; canonical comparison formulas -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

open Module

lemma exact_of_basis {R M N P ι κ : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {u : M →ₗ[R] N} {v : N →ₗ[R] P}
    (a : Basis ι R M) (b : Basis κ R P) (c : Basis (ι ⊕ κ) R N)
    (hu : ∀ i, u (a i) = c (.inl i))
    (hz : ∀ i, v (c (.inl i)) = 0)
    (hv : ∀ j, v (c (.inr j)) = b j) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let e := c.equiv (a.prod b) (Equiv.refl _)
  have h₁ : e.toLinearMap.comp u = LinearMap.inl R M P := a.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, Basis.equiv_apply, Basis.prod_apply]
    rfl
  have h₂ : v = (LinearMap.snd R M P).comp e.toLinearMap := c.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.prod_apply]
    cases i with
    | inl i => exact hz _
    | inr j => exact hv _
  have hx (x : M) : e (u x) = (x, 0) := DFunLike.congr_fun h₁ x
  have hy (y : N) : v y = (e y).2 := DFunLike.congr_fun h₂ y
  refine ⟨fun x x' h => congrArg Prod.fst ((hx x).symm.trans
    ((congrArg e h).trans (hx x'))), fun y => ?_, fun z => ?_⟩
  · rw [hy]
    exact ⟨fun h => ⟨(e y).1, e.injective ((hx _).trans <| Prod.ext rfl h.symm)⟩, by
      rintro ⟨x, rfl⟩; rw [hx]⟩
  · exact ⟨e.symm (0, z), by rw [hy, e.apply_symm_apply]⟩

open cotangent

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Monomial
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomials in a log chart

On NC pairs over fields. Using `LogSch.DivisorFacts` we translate a log chart into a
free chart of the divisorial log structure. Hence every germ invertible off
the boundary is associated to a monomial in chart coordinates.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Prelog LogSch

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι : Type}

variable {X Y : Scheme.{0}} {D : Set X}

open Filter Topology

lemma map_mem_divisorialSub_iff (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y)
    (a : X.Os (p y)) :
    p.mapOs y a ∈ divisorialSub Y (p ⁻¹' D)ᶜ y ↔
      a ∈ divisorialSub X Dᶜ (p y) := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  rw [← p.rawMap_apply, mem_divisorialSub Y _ ((p.regAt_rawMap_iff y s).mpr hs),
    mem_divisorialSub X _ hs,
    ← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  simp only [p.rawMap_apply, isUnit_map_iff, Set.mem_compl_iff, Set.mem_preimage]

open AffineSpace

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_LogCotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Log cotangent bundle on an SNC pair -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

abbrev family (f : X ⟶ S) (D : Set X) : LogFam (units S) :=
  ⟨_, (divisorial X Dᶜ).toUnits f⟩

section

variable (f D)

abbrev familyForget (f : X ⟶ S) (D : Set X) :
    (family f D).Map (cotangent.family f) (𝟙 _) :=
  ⟨(divisorial X Dᶜ).toUnits (𝟙 X), toUnits_ext ((Category.id_comp f).trans
    (Category.comp_id _).symm)⟩

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

abbrev familyMap (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    (family g E).Map (family f D) (𝟙 _) :=
  ⟨divisorialMap p s, toUnits_ext (w.trans (Category.comp_id _).symm)⟩

end

end OAI.NumberTheory.Vojta.Geometry.logCotangent
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of coordinate tuples -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

/-- Smooth of relative dimension n. -/
structure SmoothN (f : X ⟶ S) (n : ℕ) : Prop where
  smooth : Smooth f
  rdim : ∀ x, f.rdim x = n

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

end SmoothN

variable {K : Type} [Field K]

/-- SNC and smooth of relative dimension n. -/
structure SNCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  snc : SNC f D
  dim : SmoothN f n

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Discrepancy
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison section of log canonical lines

For a map p between smooth schemes of equal constant dimension over a
field, with normal crossings boundary D on target and E on source, such
that E contains the inverse image of D, we obtain a section s of

  logCanonical(E) / p* logCanonical(D),

uniquely specified by p*σD · s = σE · J(p), where σ denotes boundary section
and J(p) denotes Jacobian. Indeed p*σD is regular (nonzerodivisor) since E is
a divisor. For divisibility it suffices to see p*σD divides σE · vol(p*z)
for any tuple z from target; check this étale locally, reducing to the SNC
case done in Volume. In the case of exact inverse image, σE divides p*σD,
so s is invertible wherever p is étale.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma dvd_of_mapOs_dvd (p : Y ⟶ X) [Flat p] (y : Y) {a b : X.Os (p y)}
    (h : p.mapOs y a ∣ p.mapOs y b) : a ∣ b := by
  let := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  rw [← Ideal.mem_span_singleton,
    ← (Ideal.span {a}).comap_map_eq_self_of_faithfullyFlat (B := Y.Os y),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact h

variable {K : Type} [Field K] {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {n : ℕ}

/-- NC and smooth of constant relative dimension n. -/
structure NCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  nc : NC f D
  dim : SmoothN f n

namespace NCN

open CategoryTheory.Limits

lemma exists_split (h : NCN f D n) (k : NCN g E n) (p : Y ⟶ X) (y : Y) :
    ∃ (X' Y' : Scheme.{0}) (i : X' ⟶ X) (j : Y' ⟶ Y) (q : Y' ⟶ X'),
      Etale i ∧ Etale j ∧ j ≫ p = q ≫ i ∧ y ∈ Set.range j ∧
      SNCN (i ≫ f) (i ⁻¹' D) n ∧ SNCN (j ≫ g) (j ⁻¹' E) n := by
  obtain ⟨Y₁, b, _, ⟨y₁, rfl⟩, hy⟩ := k.nc y
  obtain ⟨X', i, _, ⟨x', e⟩, hx⟩ := h.nc ((b ≫ p) y₁)
  obtain ⟨y', _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x' y₁ e
  refine ⟨X', _, i, pullback.snd i (b ≫ p) ≫ b, pullback.fst i (b ≫ p), inferInstance,
    inferInstance, by rw [Category.assoc, pullback.condition], ⟨y', rfl⟩,
    ⟨hx, h.dim.precomp _⟩, ?_, k.dim.precomp _⟩
  rw [Category.assoc]
  exact hy.precomp (pullback.snd i (b ≫ p))

open scoped nonZeroDivisors

open Scheme.IdealSheafData

end NCN

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_PerfectField
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# SNC over a perfect field, in customary local terms

For smooth finite type we give two equivalences:
* reduced closed subset locally cut out by products of parameters;
* Zariski locally, preimage of coordinate hyperplanes in an étale chart.

We use `SmoothID.local_iff_labels` for the passage from local parameters
to global labels.
-/

section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Geo.SmoothID

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {D : Set X} {f : X ⟶ S}

open Scheme.IdealSheafData

section

variable {ι : Type} [Fintype ι]

open IsLocalRing

lemma IsLogChart.parameters {x : X} {z : ι → X.Os x} (h : IsLogChart f D x z) :
    ∃ (n : ℕ) (t : Fin n → maximalIdeal (X.Os x)),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (t i)) ∧
      (boundaryIdeal D).stalk x = Ideal.span {∏ i, (t i).val} := by
  classical
  let p := fun i => ¬ IsUnit (z i)
  let e := (Fintype.equivFin {i // p i}).symm
  let t := fun i => (⟨z (e i), (e i).prop⟩ : maximalIdeal (X.Os x))
  refine ⟨_, t, (h.chart.coord.restrict
    (Subtype.val_injective.comp e.injective)).linearIndependent_jet t, ?_⟩
  have hu : IsUnit (∏ i : {i // ¬ p i}, z i) :=
    Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ => not_not.mp i.prop
  rw [h.eqn, ← Fintype.prod_subtype_mul_prod_subtype p z,
    Ideal.span_singleton_mul_right_unit hu,
    ← e.prod_comp (fun i => z i)]

end

lemma ZariskiLocallyCrossing.exists_logChart [IsReduced S]
    (h : ZariskiLocallyCrossing f D) (x : X) :
    ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart f D x z := by
  obtain ⟨U, hx, _, _, _, ha⟩ := h x
  obtain ⟨z, hz⟩ := ha.snc.exists_logChart ⟨x, hx⟩ rfl
  exact ⟨_, exists_logChart_of_open U.ι hz⟩

variable {k : Type} [Field k] [PerfectField k] {π : X ⟶ Sp k} [CompactSpace X]

theorem snc_iff_localParameters :
    SNC π D ↔ Smooth π ∧ IsClosed D ∧ localParameters (boundaryIdeal D) := by
  constructor
  · intro h
    refine ⟨h.smooth, h.isClosed, ?_⟩
    intro x
    obtain ⟨_, hz⟩ := h.exists_logChart x rfl
    exact hz.parameters
  · rintro ⟨_, hD, hp⟩
    obtain ⟨_, _, hs, e⟩ := (local_iff_labels π _).mp hp
    refine ⟨_, _, hs, fun x => ?_⟩
    rw [← mem_support_boundaryIdeal hD, e]
    simp only [mem_support_prod, Finset.mem_univ, true_and]

theorem snc_iff_logChart :
    SNC π D ↔ IsClosed D ∧ ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart π D x z := by
  refine ⟨fun h => ⟨h.isClosed, fun x => ⟨_, h.exists_logChart x rfl⟩⟩, ?_⟩
  rintro ⟨hD, h⟩
  choose n z hz using h
  exact snc_iff_localParameters.mpr
    ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => (hz x).chart.coord.smoothAt),
      hD, fun x => (hz x).parameters⟩

theorem snc_iff_zariskiLocallyCrossing :
    SNC π D ↔ ZariskiLocallyCrossing π D :=
  ⟨SNC.zariskiLocallyCrossing, fun h =>
    snc_iff_logChart.mpr ⟨h.etale.nc.isClosed, h.exists_logChart⟩⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_RegularParameters
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# NC and SNC by products of parameters
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

open AffineSpace

variable {k : Type} [Field k] [PerfectField k] {I : X.IdealSheafData} {D : Set X}

lemma exists_prod (π : X ⟶ Sp k) [Smooth π] {x : X}
    (h : ParameterEquation (I.stalk x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsOpenImmersion p ∧ x ∈ Set.range p ∧
      ∃ (n : ℕ) (J : Fin n → Y.IdealSheafData), (p ≫ π).SNC J ∧ I.comap p = ∏ j, J j := by
  have := π.isRegularLocalRing x
  obtain ⟨n, t, hl, e⟩ := (parameterEquation_iff _).mp h
  obtain ⟨U, hx, a, _, ha, ht⟩ := (((π.smoothAt x).coord_iff_jet t).mpr hl).exists_affineSpace
  let J := fun j : Fin n => (coordIdeal (Sp k) j).comap a
  have hs : (U.ι ≫ π).SNC J := ha ▸ ((snc_coordIdeal (Fin n) (Sp k)).precomp a)
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  let y : U.toScheme := ⟨x, hx⟩
  let φ : X.Os x →+* U.toScheme.Os y := U.ι.mapOs y
  obtain ⟨V, hy, eV⟩ := shrink_eq (I := I.comap U.ι) (J := ∏ j, J j) (x := y) (by
    rw [stalk_comap]
    change (I.stalk x).map φ = _
    rw [e, Ideal.map_span, Set.image_singleton, map_prod,
      ← Ideal.prod_span_singleton, stalk_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show J j = (coordIdeal (Sp k) j).comap a from rfl, stalk_comap_coordIdeal]
    exact congrArg (fun a : U.toScheme.Os y => Ideal.span {a}) (ht j).symm)
  refine ⟨_, V.ι ≫ U.ι, inferInstance, ⟨⟨_, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc, comap_comp, eV, comap_prod]
  exact ⟨_, _, hs.precomp _, rfl⟩

open OAI.NumberTheory.Transcendence.Geo.SmoothID

omit [PerfectField k] in
lemma parameterSNC_iff_local (π : X ⟶ Sp k) [Smooth π] :
    ParameterSNC I ↔ localParameters I := by
  refine forall_congr' (fun x => ?_)
  have := π.isRegularLocalRing x
  exact parameterEquation_iff _

variable {π : X ⟶ Sp k}

omit [PerfectField k] in
lemma SNC.parameterSNC (h : SNC π D) : ParameterSNC (boundaryIdeal D) := by
  have := h.smooth
  rw [parameterSNC_iff_local π]
  intro x
  obtain ⟨_, hz⟩ := h.exists_logChart x rfl
  exact hz.parameters

omit [PerfectField k] in
lemma NC.parameterNC (h : NC π D) : ParameterNC (boundaryIdeal D) := by
  intro x
  obtain ⟨_, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨_, p, hp, y, rfl, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.parameterSNC y

lemma ParameterNC.exists_snc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) (x : X) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' I.support) ∧
      I.comap p = boundaryIdeal (p ⁻¹' I.support) := by
  obtain ⟨_, a, _, y, rfl, hy⟩ := h x
  obtain ⟨_, b, _, ⟨z, rfl⟩, _, J, hJ, e⟩ := exists_prod (a ≫ π) hy
  rw [← comap_comp] at e
  have hm : ∀ t, t ∈ (b ≫ a) ⁻¹' I.support ↔ ∃ j, t ∈ (J j).support := by
    intro t
    rw [Set.mem_preimage]
    change _ ∈ I.support ↔ _
    rw [← mem_support_comap, e, mem_support_prod]
    simp only [Finset.mem_univ, true_and]
  refine ⟨_, b ≫ a, inferInstance, ⟨z, rfl⟩, ?_, ?_⟩
  · rw [Category.assoc]
    exact ⟨_, _, hJ, hm⟩
  · rw [boundaryIdeal_eq_prod hJ hm]
    exact e

lemma ParameterNC.nc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) : NC π I.support := by
  intro x
  obtain ⟨_, _, hp, hx, hs, _⟩ := h.exists_snc π x
  exact ⟨_, _, hp, hx, hs⟩

lemma ParameterNC.eq (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) :
    I = boundaryIdeal I.support := by
  apply ext_stalk
  intro x
  obtain ⟨_, p, _, ⟨y, rfl⟩, _, e⟩ := h.exists_snc π x
  apply ideal_map_injective p y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, e]

theorem parameterNC_iff (π : X ⟶ Sp k) [Smooth π] :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support :=
  ⟨fun h => ⟨h.nc π, h.eq π⟩, fun ⟨h, e⟩ => e.symm ▸ h.parameterNC⟩

theorem nc_iff_parameterNC [Smooth π] :
    NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D) := by
  refine ⟨fun h => ⟨h.isClosed, h.parameterNC⟩, fun ⟨hD, h⟩ => ?_⟩
  simpa only [coe_support_boundaryIdeal, hD.closure_eq] using h.nc π

theorem snc_iff_parameterSNC [Smooth π] [CompactSpace X] :
    SNC π D ↔ IsClosed D ∧ ParameterSNC (boundaryIdeal D) := by
  rw [snc_iff_localParameters, parameterSNC_iff_local π,
    and_iff_right (inferInstance : Smooth π)]

theorem parameterSNC_iff (π : X ⟶ Sp k) [Smooth π] [CompactSpace X] :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e.symm ▸ h.parameterSNC⟩
  have e := h.parameterNC.eq π
  exact ⟨snc_iff_parameterSNC.mpr ⟨I.support.isClosed, e ▸ h⟩, e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end


