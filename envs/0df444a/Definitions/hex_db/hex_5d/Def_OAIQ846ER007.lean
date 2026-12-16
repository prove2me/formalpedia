-- Prove2me | Definitions.hex_db.hex_5d.Def_OAIQ846ER007
-- name    : OAIQ846ER007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:50.851342+00:00
-- url     : https://prove2.me/theorems/db5d6449-c6ba-5851-80e3-e2f29325c356
-- title:
--   Definitions bundle OAIQ846ER007 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1552 declarations of OpenAI's Lean: 1171 definitions, 25 inductive types or structures, 18 instances and 338 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_401`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_429`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_444`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_447`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_454`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_456`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_457`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_463`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_6656_1_476`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.Binary`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.Pad`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.axial`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.perp`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.transverse`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.triangle`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.wall`, `OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Indices`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.Dst`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.Extra`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.Live`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.attach`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.deg`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.output`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.piece`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Transform.term`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word.axesEquiv`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word.congr`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word.prodEquiv`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.read`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.wordLayout`, `OAI.NumberTheory.ExtendedRiemannHypothesis.HasDigitPrimes`, `OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeNonvanishing`, `OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeTransport.asChar` and 1156 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Low_Dilation`, `ExtendedRiemannHypothesis_Activation_Transfer_Momentum`, `ExtendedRiemannHypothesis_Angular_Defs`, `ExtendedRiemannHypothesis_Comparison_Frame`, `ExtendedRiemannHypothesis_Comparison_Gain`, `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_LFunction_FinitePlace`, `ExtendedRiemannHypothesis_LFunction_Hecke`, `ExtendedRiemannHypothesis_LFunction_Nonvanishing`, `ExtendedRiemannHypothesis_Label_Holds`, `ExtendedRiemannHypothesis_Marginal_LinearView`, `ExtendedRiemannHypothesis_Pressure_Bose_Split`, `ExtendedRiemannHypothesis_Pressure_Exchange_Cover`, `ExtendedRiemannHypothesis_Pressure_Exchange_Defs`, `ExtendedRiemannHypothesis_Pressure_Exchange_Law`, `ExtendedRiemannHypothesis_Pressure_Exchange_Pressure`, `ExtendedRiemannHypothesis_Pressure_Exchange_Sides`, `ExtendedRiemannHypothesis_Pressure_Exchange_Transpose`, `ExtendedRiemannHypothesis_Pressure_Mask_Embedding`, `ExtendedRiemannHypothesis_Pressure_Mask_Law`, `ExtendedRiemannHypothesis_Pressure_PL_Basic`, `ExtendedRiemannHypothesis_Pressure_PL_Pair`, `ExtendedRiemannHypothesis_Pressure_Sector_Axes`, `ExtendedRiemannHypothesis_Pressure_Sector_Presentation`, `ExtendedRiemannHypothesis_Pressure_Sector_Transform`, `ExtendedRiemannHypothesis_Pressure_Sector_Word`, `ExtendedRiemannHypothesis_Pressure_Tag_Law`, `ExtendedRiemannHypothesis_Pressure_Tag_Local`, `ExtendedRiemannHypothesis_Pressure_Tag_Phase`, `ExtendedRiemannHypothesis_Pressure_Tag_Rescale`, `ExtendedRiemannHypothesis_Pressure_Tag_Separate`, `ExtendedRiemannHypothesis_Pressure_Tag_Valid`, `ExtendedRiemannHypothesis_Price_Arch`, `ExtendedRiemannHypothesis_Price_Basic`, `ExtendedRiemannHypothesis_Price_BlockRestrictions`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Direct`, `ExtendedRiemannHypothesis_Price_Envelope_Cost`, `ExtendedRiemannHypothesis_Price_Envelope_Minorant`, `ExtendedRiemannHypothesis_Price_Height_Amp`, `ExtendedRiemannHypothesis_Price_IRes`, `ExtendedRiemannHypothesis_Price_IResAPI`, `ExtendedRiemannHypothesis_Price_Joint_Cut`, `ExtendedRiemannHypothesis_Price_Joint_Split`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_Scale`, `ExtendedRiemannHypothesis_Price_Soft`, `ExtendedRiemannHypothesis_Price_Tangent`, `ExtendedRiemannHypothesis_Primes_BandOps`, `ExtendedRiemannHypothesis_Primes_Digit_Defs`, `ExtendedRiemannHypothesis_Primes_Digit_Width`, `ExtendedRiemannHypothesis_Primes_Frob`, `ExtendedRiemannHypothesis_Primes_Round_Statement`, `ExtendedRiemannHypothesis_Primes_Scale`, `ExtendedRiemannHypothesis_Primes_Select_Statement`, `ExtendedRiemannHypothesis_Primes_Target`, `ExtendedRiemannHypothesis_Reflection_Fan_Pad`, `ExtendedRiemannHypothesis_Reflection_Fan_Splitting`, `ExtendedRiemannHypothesis_Reflection_Fan_Wall`, `ExtendedRiemannHypothesis_Reflection_Mirror_CapacityContraction`, `ExtendedRiemannHypothesis_Reflection_Mirror_CapacityVertical`, `ExtendedRiemannHypothesis_Reflection_Mirror_Data`, `ExtendedRiemannHypothesis_Reflection_Mirror_Pages`, `ExtendedRiemannHypothesis_Reflection_Mirror_Presentation`, `ExtendedRiemannHypothesis_Reflection_Mirror_Spec`, `ExtendedRiemannHypothesis_Reflection_Mirror_Strip`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistForm`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistShuffle`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistSpec`, `ExtendedRiemannHypothesis_Reflection_Probes_Batch`, `ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector`, `ExtendedRiemannHypothesis_Reflection_Probes_Depth`, `ExtendedRiemannHypothesis_Reflection_Probes_Forced`, `ExtendedRiemannHypothesis_Reflection_Probes_Future`, `ExtendedRiemannHypothesis_Reflection_Probes_Implementation`, `ExtendedRiemannHypothesis_Reflection_Probes_Model`, `ExtendedRiemannHypothesis_Reflection_Probes_Reach`, `ExtendedRiemannHypothesis_Reflection_Probes_Tariff`, `ExtendedRiemannHypothesis_Resonance_Circuit`, `ExtendedRiemannHypothesis_Resonance_CircuitOps`, `ExtendedRiemannHypothesis_Resonance_Construct_Pulse`, `ExtendedRiemannHypothesis_Resonance_Construct_Spec`, `ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry`, `ExtendedRiemannHypothesis_Resonance_Geometry_Bins`, `ExtendedRiemannHypothesis_Resonance_Geometry_Defs`, `ExtendedRiemannHypothesis_Resonance_Geometry_Fraction`, `ExtendedRiemannHypothesis_Resonance_Geometry_Mirror`, `ExtendedRiemannHypothesis_Resonance_Geometry_Support`, `ExtendedRiemannHypothesis_Resonance_Geometry_Wall`, `ExtendedRiemannHypothesis_Resonance_Integration_Foundation`, `ExtendedRiemannHypothesis_Resonance_Propagate_SeedDepth`, `ExtendedRiemannHypothesis_Resonance_Tangent_PsiPL`, `ExtendedRiemannHypothesis_Resonance_Tangent_Target`, `ExtendedRiemannHypothesis_TensorRate_Basic`, `ExtendedRiemannHypothesis_TensorRate_Blocks`, `ExtendedRiemannHypothesis_TensorRate_Coordinates`, `ExtendedRiemannHypothesis_TensorRate_Layout`, `ExtendedRiemannHypothesis_TensorRate_Spectrum`, `Transcendence_Arith_Adele_Defs`, `Transcendence_Arith_Adele_Global`, `Transcendence_Arith_Adele_Ideal`, `Transcendence_Arith_Adele_Norm`, `Transcendence_Arith_Adele_Ray`, `Transcendence_Arith_CFT_HeckeNorm`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_BaseField`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_LocalGlobal`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_Relative`, `Transcendence_Arith_Place_RelativeLemmas`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_Places`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Thesis_L`, `Transcendence_Schanuel_TensorPrice_Tensor`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`.
--
--   **Imports.** It imports the published bundle `Def_HeckeArtinLFunctions`; the bundles `OAIQ846ER000` and `OAIQ846ER001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER015`, `OAIQ846ER016`, `OAIQ846ER018`, `OAIQ846ER021`, `OAIQ846ER022`, `OAIQ846ER023`, `OAIQ846ER024`, `OAIQ846ER046` and `OAIQ846ER047`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.binary_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Valid.of_tag_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.envelope_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Kin_slope_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes_q846`; the proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_b9.hex_42.Def_HeckeArtinLFunctions
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

end Layout

/-! ## Tensor products -/

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Dilation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Momentum dilation

Normalization used in applying the transfer theorem for `r:eligible`.
Dilation by a positive scalar is a homeomorphism preserving momentum
addition and taking affine cuts to affine cuts. Thus we can pull back the
spectrum of a SpectralAlgebra along it.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Momentum

variable {c : ℝ}

def ambient (hc : 0 < c) : (Plane → EReal) ≃ₜ (Plane → EReal) :=
  .piCongrRight fun _ => (scaleE hc).toHomeomorph

lemma ambient_eval (hc : 0 < c) (x : Plane) :
    ambient hc (evalMomentum x) = evalMomentum (c • x) := by
  funext u
  change scaleE hc (evalMomentum x u) = _
  simp only [evalMomentum, inner_smul_right, scaleE_coe]

/-- Dilation homeomorphism of momentum space. -/
def dilation (hc : 0 < c) : Momentum ≃ₜ Momentum :=
  (ambient hc).sets (scale_closure hc _ _ (ambient_eval hc)).symm

lemma coord_dilation (hc : 0 < c) (P : Momentum) (u : Plane) :
    (dilation hc P).coord u = scaleE hc (P.coord u) := by rfl

lemma dilation_of (hc : 0 < c) (x : Plane) : dilation hc (of x) = of (c • x) :=
  Subtype.ext (ambient_eval hc x)

lemma dilation_zero (hc : 0 < c) : dilation hc 0 = 0 := by
  change dilation hc (of 0) = of 0
  simpa only [smul_zero] using dilation_of hc 0

lemma dilation_sumsTo (hc : 0 < c) (X Y Z : Momentum) :
    SumsTo (dilation hc X) (dilation hc Y) (dilation hc Z) ↔ SumsTo X Y Z := by
  let f (xy : Plane × Plane) := (of xy.1, of xy.2, of (xy.1 + xy.2))
  let e := (dilation hc).prodCongr ((dilation hc).prodCongr (dilation hc))
  change (X, Y, Z) ∈ e ⁻¹' closure (range f) ↔ (X, Y, Z) ∈ closure (range f)
  rw [scale_closure hc]
  intro xy
  simp [e, f, dilation_of, smul_add]

end Momentum

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Momentum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Topology and linear coordinates of momentum space

We use ordinary topology of a compact subspace of a product. Note that since the indexing
is uncountable, it's important not to rely on sequential compactness.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace


instance instT2Space : T2Space Momentum := inferInstanceAs (T2Space ↥(closure (range evalMomentum)))
instance instCompactSpace : CompactSpace Momentum := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instSigmaFiniteRealRayMeasure _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

/-- Λ: half arc length times `dr/r²` in polar coordinates. -/
def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

/-! ## Map identities -/

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  ext s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  ext s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y

/-! ## Local maps -/

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    ext s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

/-! ## Decomposition into site indices -/

theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

variable {E' X Y Z : Type}

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

namespace Holds

lemma mono (hx : V.Holds s x) (h : V ≤ W) : W.Holds s x := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx (h e)
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

lemma comap (hx : V.Holds s x) (f : E' → E) :
    (V.comap f).Holds s (fun e => x (f e)) := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx e
  | combine _ _ hz hx hy => exact hx.combine hy fun _ _ => hz _ _
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

end Holds

namespace HoldsOn
variable {S : Set Plane}

lemma mono (hx : V.HoldsOn S x) (h : V ≤ W) : W.HoldsOn S x :=
  fun s hs => (hx s hs).mono h

lemma comap (hx : V.HoldsOn S x) (f : E' → E) :
    (V.comap f).HoldsOn S (fun e => x (f e)) :=
  fun s hs => (hx s hs).comap f

lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.HoldsOn S x) (h : V.comap f ≤ W) :
    W.HoldsOn S (fun e => x (f e)) :=
  (hx.comap f).mono h

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

instance instFiniteDimensionalReal : FiniteDimensional ℝ Pair :=
  prodIso.symm.toLinearEquiv.finiteDimensional

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

instance instIsOrderedModuleReal : IsOrderedModule ℝ PL where
  smul_le_smul_of_nonneg_left _ ha _ _ h P := mul_le_mul_of_nonneg_left (h P) ha
  smul_le_smul_of_nonneg_right _ hf _ _ h P := mul_le_mul_of_nonneg_right h (hf P)

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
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

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths, balanced generators and representatives: shared data

See “Widths and representatives” and “What one digit must do” in the manuscript.
`DigitPrime K` packages a principal degree-one unramified prime and auxiliary choices.
The residue maps take values in `ZMod`, convenient e.g. when cyclic additive structure
is used. Archimedean estimates use a width predicate: the second argument is a
**log width** (positive in final uses as a height allowance, not required positive
by the definition; impose nonnegativity separately when needed).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain

/-- Existence with arbitrarily large rational prime. -/
abbrev HasDigitPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ P : DigitPrime K, n < P.q

namespace DigitPrime

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- Prime scale. -/
def X : ℝ := Xval s.b s.m

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_IRes
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions with entries in a fixed subring

Analogous to `Layout.Res`, requiring local matrices to have entries
in the subring (in particular we can limit the scalars to integral
elements at a finite place).
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Integral restriction, i.e. restriction via a pure kernel over the subring.
As for `Res`, intended for use under finiteness hypotheses. -/
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Gain
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite comparison interface

* `Admissible`: as r:admissible with parameters explicit at a single
  scale; see also variations noted in the low and test definitions.
* `gain`: normalized excess price (r:normalized).
* `UnboundedGain`: quantified existence of the geometric construction
  with arbitrarily large gain.
* `GainLowerBound` supplies the lower bound used to deduce the critical line.

These configurations are of twofold interest. On the construction
side of the comparison we want `UnboundedGain` when the digit prime
is sufficiently large. On the arithmetic side we want an eventual
upper bound on `gain` (at fixed size parameter) under the prime
excess assumption. We will use the **same** fixed pair of prices
on both sides.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}

/-- Constructing an admissible example with growing gain per lane. -/
def UnboundedGain (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ R ≤ gain H J V lows y

/-- Target theorem on the constructive side. Relative to r:construction:

* Arbitrary number field; arbitrary pair of cold plane prices suffice here.
* Adjusted scales, low requirements and test (see definitions).
* We state arbitrarily large gain rather than an explicit growth rate. -/
def GainLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
    1000000 ≤ Q.q → ∀ sa H J, UnboundedGain Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry specification for sharing the difference

See Section "Sharing the difference" (a:chosenprofile). The output is
held at a set of anchors. The shares of a difference are held at further
sites, giving a read profile.

We specify the geometry by
* profile constraints (the digit theorem can be applied);
* a lower bound on the width gain at `finalSite`;
* an integral lower bound useful for read cost on an independent label held
  at the anchors;
* a dichotomy to help verify the tag condition on the output.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/-- Sites. (Copies at zero implicit.) -/
structure ReadFrame where
  /-- Where the output is held. -/
  anchors : Finset Plane
  /-- Where shares are held. -/
  shares : Fin 3 → Finset Plane

namespace ReadFrame

variable (r : ReadFrame)

/-- Cell for output. -/
def cell : Cell := Cell.hull r.anchors

end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le

lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)

lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]

end Semiring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

@[reducible] noncomputable def ec81416_6656_1_401 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_6 i)

@[reducible] noncomputable def ec81416_6656_1_429 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_401 i)

@[reducible] noncomputable def ec81416_6656_1_444 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_399 i)

@[reducible] noncomputable def ec81416_6656_1_447 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_414 i)

@[reducible] noncomputable def ec81416_6656_1_454 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_429 i)

@[reducible] noncomputable def ec81416_6656_1_456 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_60 ec81416_6656_1_212 (ec81416_6656_1_447 i)

@[reducible] noncomputable def ec81416_6656_1_457 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_447 i)

@[reducible] noncomputable def ec81416_6656_1_463 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_456 i)

@[reducible] noncomputable def ec81416_6656_1_476 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6656_1_470 i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real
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

namespace Place

variable (v : Place K)

lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)

open Filter

end Place

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.map_id _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

variable {p}

variable (v : PPlace K p)

instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

end Place

open Function

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

variable {v}

variable (v)

variable {v}

variable (v)

lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

instance instFiniteDimensionalRealCompletionInf : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)

lemma proper : ProperSpace (Place.inf v).Completion := inferInstance

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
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

instance instProperSpaceCompletion (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)

end Place

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

/-- Not an instance; scalar extension between compatible completions. -/
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]

lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _

lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _

lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm

section
variable (K) [Algebra K L]

/-- Non-instance for a subfield acting. -/
abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)

omit [NumberField K] in
lemma subAlgebra_tower (w : Place L) :
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end

lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative places, orders, local norms -/

section
noncomputable section

open NumberField Function Filter

namespace OAI.NumberTheory.Transcendence.Arith


variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

instance instMulActionAlgEquiv [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)

end Place

namespace FinPlace

instance instMulActionAlgEquiv [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))

end FinPlace

namespace Place

def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg

variable {i : K →+* L} {v : Place K} {w : Place L}

/-- Completion map on units. -/
def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom

/-- Local field norm on units. -/
def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

/-- Fibre over a place. -/
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance instFintypeAbove (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype

lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]

lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]

lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)

@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp

lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective

lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)

@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl

lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x

@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)

@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)

end Place

namespace Place

variable {i : K →+* L} {v : Place K} {w : Place L}

lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)

lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))

end FinPlace

namespace Place

lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩

variable [Algebra K L] (g : Gal(L/K)) (w : Place L)

omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..

omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..

omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]

instance instMulActionAlgEquivAboveAlgebraMap (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)

@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl

end Place

namespace FinPlace

open Place

variable (i : K →+* L) (v : FinPlace K)

variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)

@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))

omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_FinitePlace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport finite places along isomorphisms -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Identify finite places along an isomorphism (contravariantly). -/
def finPlaceEquiv (e : K ≃+* L) : FinPlace L ≃ FinPlace K where
  toFun := FinPlace.comap e.toRingHom
  invFun := FinPlace.comap e.symm.toRingHom
  left_inv v := Place.fin.inj (Place.comap_symm_eq e (w := .fin v) rfl)
  right_inv v := Place.fin.inj (Place.comap_symm_eq e.symm (w := .fin v) rfl)

@[simp]
theorem finPlaceEquiv_symm (e : K ≃+* L) :
    (finPlaceEquiv e).symm = finPlaceEquiv e.symm := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Place

variable (v : Place K)

lemma mem_subgroup (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (¬v.IsInf → ‖(x : v.Completion)‖ = 1) := by cases v <;> simp

end Place

namespace Idele

variable (v : Place K)

lemma ext {x y : Idele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

lemma continuous_eval : Continuous (eval v) := RestrictedProduct.continuous_eval v

end Idele

/-! ### Topology -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_L
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

/-- The inverse local Euler factor. Arithmetic-Frobenius normalization. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)

/-- Specification of the (S-imprimitive) L-function. -/
structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)

/-- Hecke L-function omitting primes in S. -/
def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0

end CFT.Hecke

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Internal forms of Corollary 1.2

We derive these within the representation theory and class field theory
framework of OAI.NumberTheory.Transcendence, before transport to the external statements
in `LFunction.EulerFactors`. Here `HeckeNonvanishing` refers to the meromorphic continuation
specified by `Thesis.LTheory`, and `ArtinNonvanishing` to the one specified by
`Artin.ComplexTheory`; meromorphic functions are taken in normal form,
so the assertion excludes poles as well.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField

/-- No off-line strip divisor, for Hecke L-functions. -/
def HeckeNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : CFT.Hecke K)
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → χ.L S s ≠ 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Places
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Places over a set of primes. -/

section

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]

/-- Places over S and infinity. -/
def places (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim True (· ∈ S)}

variable {K} {S : Set Nat.Primes}

@[simp] lemma inf_mem_places (v : NumberField.InfinitePlace K) :
    Place.inf v ∈ places K S := trivial

@[simp] lemma fin_mem_places (v : FinPlace K) :
    Place.fin v ∈ places K S ↔ v.resPrime ∈ S := Iff.rfl

@[simp] lemma comap_mem_places (f : K →+* L) (w : Place L) :
    w.comap f ∈ places K S ↔ w ∈ places L S := by simp [places]

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

variable {K S}

variable {L : Type*} [Field L] [NumberField L]

/-- Generator of a (positive) prime power ideal. -/
@[expose] def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ray
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

def pi (U : ∀ v : Place K, Set v.Completionˣ) : Set (Idele K) := RProd.pi U

end Idele

namespace Idele

variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}

def box (V : ∀ v : Place K, Subgroup v.Completionˣ) : Subgroup (Idele K) where
  carrier := pi fun v => V v
  one_mem' := fun v => (V v).one_mem
  mul_mem' hx hy v := (V v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (V v).inv_mem (hx v)

/-! ### Block coordinates -/

variable {S : Set (Place K)}

def block (S : Set (Place K)) : Idele K →* ((v : S) → v.val.Completionˣ) where
  toFun y w := y w
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma block_apply (y : Idele K) (w : S) : block S y w = y w := rfl

/-- Inclusion of a finite block. -/
def packs (S : Set (Place K)) (hS : S.Finite) :
    ((v : S) → v.val.Completionˣ) →* Idele K where
  toFun y := ⟨fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 1, by
    filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw
    simp [show w ∉ S from hw]⟩
  map_one' := ext fun w => by change (if _ : w ∈ S then (1 : w.Completionˣ) else 1) = 1; split <;> rfl
  map_mul' y z := ext fun w => by
    change (if h : w ∈ S then y ⟨w, h⟩ * z ⟨w, h⟩ else (1 : w.Completionˣ)) =
      (if h : w ∈ S then y ⟨w, h⟩ else (1 : w.Completionˣ)) *
        (if h : w ∈ S then z ⟨w, h⟩ else (1 : w.Completionˣ))
    split
    · rfl
    · simp

section

variable (hS : S.Finite) (y : (v : S) → v.val.Completionˣ)

lemma packs_of_mem (hv : v ∈ S) : packs S hS y v = y ⟨v, hv⟩ := dite_eq_left hv

@[simp] lemma block_packs : block S (packs S hS y) = y := funext fun w => packs_of_mem hS y w.property

end

lemma mem_subgroup_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ} :
    v.ord y = 0 ↔ y ∈ (Place.fin v).subgroup := by
  simp [FinPlace.ord_eq_iff]

/-! ### S-ideles -/

/-- Units away from S (at finite places). -/
def level (S : Set (Place K)) : Subgroup (Idele K) :=
  box fun w => if w ∈ S then ⊤ else w.subgroup

def clearsPow (S : Set (Place K)) (m : ℕ) : Prop :=
  ∀ x : Idele K, x ^ m ∈ level S ⊔ diag.range

section Extend

variable {m : ℕ} (h : clearsPow S m) {G : Type*} [CommGroup G] (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1)

def represents (S : Set (Place K)) (m : ℕ) (x : Idele K) (y : level S) : Prop :=
  x ^ m / (y : Idele K) ∈ diag.range

lemma clearsPow.represents (h : clearsPow S m) (x : Idele K) :
    ∃ y, represents S m x y := by
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.mp (h x)
  refine ⟨⟨y, hy⟩, ?_⟩
  change x ^ m / y ∈ diag.range
  rwa [← e, mul_div_cancel_left]

def extendFun (h : clearsPow S m) (f : level S →* G) (x : Idele K) : G :=
  f (h.represents x).choose

include hf

lemma extendFun_eq {x : Idele K} {y : level S} (hy : represents S m x y) :
    extendFun h f x = f y := by
  let z := (h.represents x).choose
  change f z = f y
  have hz : represents S m x z := (h.represents x).choose_spec
  have hh : (z : Idele K) / y ∈ diag.range := by
    have he := diag.range.div_mem hy hz
    rwa [div_div_div_cancel_left] at he
  obtain ⟨a, ha⟩ := hh
  have ha' : diag a ∈ level S := ha ▸ (level S).div_mem z.2 y.2
  rw [← div_eq_one, ← map_div, show z / y = ⟨diag a, ha'⟩ from Subtype.ext ha.symm, hf]

/-- Extension of an m-th power to all ideles, trivial on principal ideles. -/
def extend (h : clearsPow S m) (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1) :
    Idele K →* G where
  toFun := extendFun h f
  map_one' := by
    have : represents S m 1 1 := by simp [represents]
    rw [extendFun_eq h f hf this, map_one]
  map_mul' x y := by
    obtain ⟨u, hu⟩ := h.represents x
    obtain ⟨v, hv⟩ := h.represents y
    rw [extendFun_eq h f hf hu, extendFun_eq h f hf hv, ← map_mul]
    apply extendFun_eq h f hf
    rw [represents, mul_pow, Subgroup.coe_mul, mul_div_mul_comm]
    exact diag.range.mul_mem hu hv

@[simp] lemma extend_apply (y : level S) : extend h f hf y = f y ^ m := by
  rw [← map_pow]
  exact extendFun_eq h f hf (by simp [represents])

@[simp] lemma extend_diag (a : Kˣ) : extend h f hf (diag a) = 1 := by
  rw [← map_one f]
  exact extendFun_eq h f hf (by
    simp only [represents, Subgroup.coe_one, div_one, ← map_pow]
    exact ⟨_, rfl⟩)

end Extend

/-! ### Ray quotients -/

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Norm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality of ideles

* `map` (extension): covariant, placewise.
* `normMap` (norm): contravariant, product over places above.
* Their functoriality, continuity, interaction with single-place
  elements; projection formula; action on level subgroups.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}

namespace Place
variable {i : K →+* L}

lemma mapUnits_mem (h : w.comap i = v) (x : v.Completionˣ) :
    mapUnits h x ∈ w.subgroup ↔ x ∈ v.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_mapUnits]

lemma normMap_mem (h : w.comap i = v) (y : w.Completionˣ) :
    normMap h y ∈ v.subgroup ↔ y ∈ w.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_normMap,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) (relDeg_pos _ _).ne']

end Place

namespace Idele

variable (i : K →+* L)

def map : Idele K →* Idele L :=
  RestrictedProduct.mapAlongMonoidHom (fun v : Place K => v.Completionˣ)
    (fun w : Place L => w.Completionˣ) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)

lemma continuous_map : Continuous (map i) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun w : Place L => w.Completionˣ)
    (A₁ := fun v : Place K => v.subgroup) (A₂ := fun w : Place L => w.subgroup)
    (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
    (fun _ => Place.continuous_mapUnits rfl)

@[simp] lemma map_diag (a : Kˣ) :
    map i (diag a) = diag (Units.map i.toMonoidHom a) :=
  ext fun w => Place.mapUnits_algebraUnits (i := i) (w := w) rfl a

def normMap : Idele L →* Idele K where
  toFun y := ⟨fun v => ∏ z : Place.Above i v, Place.normMap z.property (y z.val),
    (Place.eventually_above i y.2).mono fun v hv =>
      v.subgroup.prod_mem (fun z _ => (Place.normMap_mem _ _).mpr (hv z))⟩
  map_one' := ext fun _ => Finset.prod_eq_one (fun _ _ => map_one _)
  map_mul' y z := ext fun v => by
    change (∏ w : Place.Above i v, Place.normMap w.property ((y * z) w.val)) = _ * _
    simp only [RestrictedProduct.mul_apply, map_mul, Finset.prod_mul_distrib]
    rfl

lemma normMap_apply (y : Idele L) (v : Place K) :
    normMap i y v = ∏ z : Place.Above i v, Place.normMap z.property (y z.val) := rfl

lemma normMap_apply_mem (y : Idele L) {v : Place K}
    (hy : ∀ w : Place.Above i v, y w.val ∈ w.val.subgroup) :
    normMap i y v ∈ v.subgroup :=
  v.subgroup.prod_mem (fun w _ => (Place.normMap_mem w.property _).mpr (hy w))

lemma continuous_normMap : Continuous (normMap i) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff.mpr ⟨fun v => ?_, ?_⟩
  · simp only [normMap_apply]
    exact (continuous_finsetProd _ (fun w _ =>
      (Place.continuous_normMap _).comp (continuous_eval w.val))).tendsto y
  · obtain ⟨-, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 y))
    exact ⟨_, Place.eventually_above i (show ∀ᶠ w in cofinite, w ∈ S from hs),
      he.mono fun z hz _ hv => normMap_apply_mem i z (fun w => hz _ (hv w))⟩

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ideal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.div_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.inv_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.mul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.ne_zero _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.one_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.prod_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.twist_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ideal and ideal class maps; compact representatives; discreteness

Ideals obtained from valuations. S-ideles generate mod the diagonal when
S kills the class group, thus for S sufficiently large. Also, away from
the class-group obstruction, we can use S-ideles for arbitrary S after
taking the classNumber-th power.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open FractionalIdeal
open scoped nonZeroDivisors

def idealFn (x : Idele K) : (FracIdeal K)ˣ :=
  Units.mk0 (∏ᶠ v : FinPlace K, (v.asIdeal : FracIdeal K) ^ v.ord (x (.fin v))) (by
    apply finprod_ne_zero
    intro v
    exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

lemma count_idealFn (x : Idele K) (v : FinPlace K) :
    count K v (idealFn x).val = v.ord (x (.fin v)) :=
  count_finprod K v _ ((Place.eventually_iff_fin.mp x.2).mono fun _ hv => mem_subgroup_ord.mpr hv)

/-- Ideal from valuations. -/
def ideal : Idele K →* (FracIdeal K)ˣ where
  toFun := idealFn
  map_one' := ideal_ext (fun _ => by rw [count_idealFn, Units.val_one, count_one]; simp)
  map_mul' x y := ideal_ext (fun _ => by
    rw [count_idealFn, Units.val_mul,
      count_mul _ _ (idealFn x).ne_zero (idealFn y).ne_zero, count_idealFn, count_idealFn]; simp)

@[simp] lemma count_ideal (x : Idele K) (v : FinPlace K) :
    count K v (ideal x).val = v.ord (x (.fin v)) :=
  count_idealFn _ _

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_LocalGlobal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local-global decompositions and stabilizers -/

section
noncomputable section

open NumberField Function
open scoped Classical TensorProduct

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}

section

variable [Algebra K L]

-- Only used locally: never use when completions alias on both sides.
abbrev Above.algebra (w : Above (algebraMap K L) v) :
    NormedAlgebra v.Completion w.val.Completion :=
  mapAlgebra _ w.property

attribute [local instance] Above.algebra

lemma Above.finite (w : Above (algebraMap K L) v) :
    FiniteDimensional v.Completion w.val.Completion := mapAlgebra_finite _ w.property

attribute [local instance] Above.finite

variable (L v)

lemma span_diagonal (S : Submodule v.Completion
    ((w : Above (algebraMap K L) v) → w.val.Completion))
    (h : ∀ x : L, algebraMap L _ x ∈ S) (y) : y ∈ S :=
  (denseRange_algebraMap_pi Subtype.val_injective).induction_on y
    S.closed_of_finiteDimensional h

variable (F : Type*) [Field F] [Algebra K F] [Algebra v.Completion F]
  [IsScalarTower K v.Completion F]

/-- Restrict a completion embedding to L. -/
def resEmb : (Σ w : Above (algebraMap K L) v, w.val.Completion →ₐ[v.Completion] F) →
    (L →ₐ[K] F)
  | ⟨w, σ⟩ =>
    letI := w.val.subAlgebra K
    haveI := w.val.subAlgebra_tower K
    haveI := mapAlgebra_tower w.property
    (σ.restrictScalars K).comp (IsScalarTower.toAlgHom ..)

@[simp] lemma resEmb_apply (w : Above (algebraMap K L) v)
    (σ : w.val.Completion →ₐ[v.Completion] F) (x : L) :
    resEmb L v F ⟨w,σ⟩ x = σ (algebraMap L w.val.Completion x) := rfl

lemma resEmb_injective : Injective (resEmb L v F) := by
  rintro ⟨w, σ⟩ ⟨z, τ⟩ h
  have he (y : (i : Above (algebraMap K L) v) → i.val.Completion) : σ (y w) = τ (y z) :=
    span_diagonal L v
      (LinearMap.eqLocus (σ.toLinearMap.comp (LinearMap.proj w))
        (τ.toLinearMap.comp (LinearMap.proj z))) (fun x => DFunLike.congr_fun h x) y
  have hw : z = w := by
    by_contra hne
    simpa [hne] using he (Pi.single w 1)
  subst z
  congr 1
  ext y
  simpa using he (Pi.single w y)

lemma resEmb_bijective [IsAlgClosed F] : Bijective (resEmb L v F) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨resEmb_injective .., ?_⟩
  rw [Fintype.card_sigma, AlgHom.card, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (AlgHom.card ..).trans (finrank_eq w.property)

variable {L}

lemma prod_norm (x : L) :
    ∏ w : Above (algebraMap K L) v,
      Algebra.norm v.Completion (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.norm K x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K]
  simp_rw [Algebra.norm_eq_prod_embeddings v.Completion E]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)

lemma prod_normMap (x : Lˣ) :
    ∏ w : Above (algebraMap K L) v, normMap w.property (w.val.algebraUnits x) =
    v.algebraUnits (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [Units.coe_prod]
  exact prod_norm v x.val

end

open MulAction

end OAI.NumberTheory.Transcendence.Arith.Place
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Global
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global norms and Galois groups

Diagonal compatibility for idele norms; norm by product over the group.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

variable (K) {L : Type*} [Field L] [NumberField L] [Algebra K L]

lemma normMap_diag (y : Lˣ) :
    normMap (algebraMap K L) (diag y) = diag (Units.map (Algebra.norm K) y) :=
  ext (fun v => Place.prod_normMap v y)

end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_BaseField
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local norms and traces to ℝ, ℚ_p; signs -/

section
noncomputable section

open NumberField Function
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

open Place

variable {p : ℕ} [Fact p.Prime]

variable (v : PPlace ℚ p)

def ratEquiv : v.place.Completion ≃ₐ[ℚ_[p]] ℚ_[p] :=
  (AlgEquiv.ofBijective (Algebra.ofId ..)
    ⟨(algebraMap ℚ_[p] v.place.Completion).injective, algebraMap_surjective_of_dimOne _
      (v.finrank.trans v.place.rat_deg)⟩).symm

@[simp] lemma norm_ratEquiv (x : v.place.Completion) :
    ‖v.ratEquiv x‖ = ‖x‖ := by
  rw [← norm_algebraMap' v.place.Completion, algebraMap_equivSelf]

@[simp] lemma ratEquiv_algebraMap (q : ℚ) :
    v.ratEquiv (algebraMap ℚ _ q) = q := by
  exact map_ratCast v.ratEquiv q

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_HeckeNorm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change by norm, restriction by idèle inclusion
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)

section Norm
variable (ψ : Hecke K)

/-- Base change by norm. -/
def baseChange : Hecke L where
  toChar := ψ.toChar.comp _ (Idele.continuous_normMap i)
  principal x := by
    let := i.toAlgebra
    change ψ (Idele.normMap (algebraMap K L) (Idele.diag x)) = 1
    rw [Idele.normMap_diag, apply_diag]

@[simp] lemma baseChange_apply (x) :
    ψ.baseChange i x = ψ (Idele.normMap i x) := rfl

end Norm

section Restrict
variable (ψ : Hecke L)

/-- Restriction along the idèle inclusion. -/
def restrictTo : Hecke K where
  toChar := ψ.toChar.comp _ (Idele.continuous_map i)
  principal := by simp

@[simp] lemma restrictTo_apply (x) :
    ψ.restrictTo i x = ψ (Idele.map i x) := rfl

end Restrict

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting the Hecke critical-line assertion

We compare the place-indexed idèles of `Transcendence.Arith` with
the units of Mathlib's adèle ring. Pullback along the comparison map
preserves the Euler factors of finite-order Hecke characters.
Invariance of those factors under field isomorphisms lets us
transport the assertion from subfields of ℂ to any number field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField OAI.NumberTheory.Transcendence Arith Filter

variable {K : Type} [Field K] [NumberField K]

namespace HeckeTransport

/-! ### Comparison on idèles -/

section Finite
variable (v : FinPlace K)

def finiteSeed : WithAbs v.abv →+* v.adicCompletion K :=
  (FinitePlace.embedding v).comp (WithAbs.equiv _).toRingHom

lemma continuous_finiteSeed : Continuous (finiteSeed v) := by
  have eq (x) : ‖finiteSeed v x‖ = ‖x‖ ^ v.deg :=
    (v.abv_pow_deg x.ofAbs).symm
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [eq]
  have h : Continuous fun x : WithAbs v.abv => ‖x‖ ^ v.deg := by fun_prop
  simpa [v.deg_pos.ne'] using h.tendsto 0

/-- Canonical comparison on local fields by continuity. -/
def finiteMap : v.place.Completion →+* v.adicCompletion K :=
  (UniformSpace.Completion.extensionHom _ (continuous_finiteSeed v)).comp
    v.place.completionEquiv.toRingHom

lemma finiteMap_algebraMap (x : K) :
    finiteMap v (algebraMap K _ x) = algebraMap K _ x :=
  UniformSpace.Completion.extensionHom_coe _ (continuous_finiteSeed v) (.toAbs _ x)

lemma continuous_finiteMap : Continuous (finiteMap v) :=
  (UniformSpace.Completion.continuous_extension (f := finiteSeed v)).comp
    v.place.completionEquiv_isometry.continuous

lemma norm_finiteMap (x) : ‖finiteMap v x‖ = ‖x‖ ^ v.deg := by
  refine v.place.denseRange_algebraMap.induction_on x
    (isClosed_eq (continuous_finiteMap v).norm (continuous_norm.pow _)) fun t => ?_
  rw [finiteMap_algebraMap, Place.norm_algebraMap]
  exact (v.abv_pow_deg t).symm

def localUnits : v.place.Completionˣ →* (v.adicCompletion K)ˣ :=
  Units.map (finiteMap v).toMonoidHom

def localComponent : v.place.Completionˣ →* v.adicCompletion K :=
  (finiteMap v).toMonoidHom.comp (Units.coeHom _)

lemma continuous_localComponent : Continuous (localComponent v) :=
  (continuous_finiteMap v).comp Units.continuous_val

lemma mapsTo_localComponent :
    Set.MapsTo (localComponent v) v.place.subgroup (v.adicCompletionIntegers K) := by
  intro x hx
  rw [SetLike.mem_coe, v.mem_adicCompletionIntegers _ K]
  change Valued.v (finiteMap v x) ≤ 1
  rw [← Valued.toNormedField.norm_le_one_iff, norm_finiteMap,
    (Place.mem_subgroup_fin _ _).mp hx, one_pow]

end Finite

section Global

omit [NumberField K] in
lemma tendsto_fin : Tendsto (@Place.fin K _) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (fun _ _ => Place.fin.inj)

def finiteComponent : Idele K →* IsDedekindDomain.FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongMonoidHom
    (B₁ := Place.subgroup)
    (B₂ := fun v : FinPlace K => v.adicCompletionIntegers K)
    _ _ Place.fin tendsto_fin localComponent (.of_forall mapsTo_localComponent)

lemma continuous_finiteComponent : Continuous (finiteComponent (K := K)) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun v : FinPlace K => v.adicCompletion K)
    (A₁ := fun v => v.subgroup) (A₂ := fun v => v.adicCompletionIntegers K)
    Place.fin tendsto_fin
    (fun v : FinPlace K => localComponent v) (.of_forall mapsTo_localComponent)
    continuous_localComponent

def infiniteMap (v : InfinitePlace K) : (Place.inf v).Completion ≃+* v.Completion :=
  (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm

lemma continuous_infiniteMap (v : InfinitePlace K) : Continuous (infiniteMap v) :=
  (show Isometry (infiniteMap v) from Isometry.of_dist_eq fun _ _ => rfl).continuous

def infiniteComponent : Idele K →* InfiniteAdeleRing K :=
  MonoidHom.pi fun v => (infiniteMap v).toRingHom.toMonoidHom.comp
    ((Units.coeHom _).comp (Idele.eval (.inf v)))

lemma continuous_infiniteComponent : Continuous (infiniteComponent (K := K)) :=
  continuous_pi fun v => (continuous_infiniteMap v).comp
    (Units.continuous_val.comp (Idele.continuous_eval _))

/-- The map on idèles. -/
def ideleMap : Idele K →* (AdeleRing (𝓞 K) K)ˣ :=
  (infiniteComponent.prod finiteComponent).toHomUnits

lemma continuous_ideleMap : Continuous (ideleMap (K := K)) := by
  have c := (continuous_infiniteComponent (K := K)).prodMk continuous_finiteComponent
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_inv⟩

lemma ideleMap_diag (x : Kˣ) :
    ideleMap (Idele.diag x) =
      Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x := by
  apply Units.ext
  exact Prod.ext rfl (IsDedekindDomain.FiniteAdeleRing.ext K (fun v => finiteMap_algebraMap v x))

end Global

open scoped Classical

/-! ### Comparison on characters -/

variable (χ : HeckeCharacter K)

lemma mem_qbar (x) : χ.character x ∈ qbar := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn ((h x).symm ▸ isAlgebraic_one))

def asChar : CFT.Char (Ideles K) where
  toMonoidHom := χ.character.toMonoidHom.codRestrict qbar (mem_qbar χ)
  isOpen_ker := by
    obtain ⟨n, hn, h⟩ := χ.finite_order
    let S := (Polynomial.nthRoots n (1 : ℂ)).toFinset
    have hx (x) : χ.character x ∈ S :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (h x))
    convert (isOpen_discrete {z : S | (z : ℂ) = 1}).preimage (χ.character.continuous.subtype_mk hx)
    ext x
    exact Subtype.ext_iff

/-- The character viewed in the place-indexed model. -/
def asHecke : CFT.Hecke K where
  toChar := (asChar χ).comp ideleMap continuous_ideleMap
  principal x := Subtype.ext <| by
    change χ.character (ideleMap (Idele.diag x)) = (1 : ℂ)
    rw [ideleMap_diag, χ.principal]

/-! ### Transport along isomorphisms -/

end HeckeTransport

open HeckeTransport

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_LinearView
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marginal bound (statement)
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {S : Type}

/-- Copies of signals L at the specified sites s. -/
def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))

/-- A list of integer linear signals copied at specified sites. -/
def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L

variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}

/-- Marginal bound for copying additional linear signals.

In V, the center has a label determining the tuple x; copies of the old
signals are already available at their specified sites. Compare the cost
of appending new signals to the cost of appending them in the fresh context
where x ranges freely at center, with only the old signals previously copied.
-/
def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Word
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Words for graded sectors

We encode the finitely many infinite legs by two Finsupps (row and tap powers).
Words are copy-wise degree indices at fixed total; thus finite despite the
infinite legs.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace Word

variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}

instance instFiniteNat {d : ℕ} : Finite (Word n d) := finite

/-- Word on a product tuple resolved into its two blocks. -/
def prodEquiv {D' : Type*} [AddCommMonoid D'] (n : ℕ) (d : D × D') :
    Word n d ≃ (Word n d.1 × Word n d.2) where
  toFun a :=
    (⟨fun i => (a i).1, by rw [← Prod.fst_sum, sum_eq]⟩,
     ⟨fun i => (a i).2, by rw [← Prod.snd_sum, sum_eq]⟩)
  invFun p :=
    ⟨fun i => (p.1 i, p.2 i), Prod.ext
      (by rw [Prod.fst_sum]; exact sum_eq _)
      (by rw [Prod.snd_sum]; exact sum_eq _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Word on a Finsupp resolved into one word per axis. -/
def axesEquiv {I : Type*} [Finite I] (n : ℕ) (d : I →₀ D) :
    Word n d ≃ ((j : I) → Word n (d j)) where
  toFun a j := ⟨fun i => a i j, by rw [← Finsupp.finsetSum_apply, sum_eq]⟩
  invFun p :=
    ⟨fun i => Finsupp.equivFunOnFinite.symm (fun j => p j i), Finsupp.ext fun j =>
      by simp [Finsupp.finsetSum_apply]⟩
  left_inv a := ext fun i => by simp
  right_inv p := by ext; simp

end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting tap and row degrees

When adding a family of taps, `Graded.splitTaps` splits the new degrees into
the old degrees and a finsupp of degrees for the new taps. `splitTap` is
the one-tap version with a natural-number index. Similarly `splitRows` splits
off new row degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Graded

variable {X I J : Type}

/-- Split off the degrees for a new batch of taps. -/
def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm

@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl

@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl

/-- Split off the degree for a single new tap. -/
def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))

@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl

@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl

variable {Y : Type}

/-- Split off the degrees for a new batch of rows. -/
def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))

@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl

@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl

@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison

Pricings and phase weights in the local argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/-- Pair of pricings to be compared at scale `t`.

We do not need homogeneity of the cold price. -/
structure Admissible (D : LocalData R K p) (t : ℝ) (P H : Pricing R K) : Prop where
  pos : 0 < t
  hot_map : P.map = D.φ
  cold_map : H.map = D.φ
  trivial : H.v = trivAV K
  hot : Real.log (P.v p) = -(D.c * Real.log p) / t
  bound {X : Type} [Finite X] (l : Layout Plane X) {x : X → K} (h : ∀ i, P.v (x i) ≤ 1) :
    P.price.val l x ≤ H.price.val l x

/-- Phase of a signal x with zero constant term. Weight e(S^n x),
with e(Z) = exp(π Z). -/
def phase [CharZero K] (D : LocalData R K p) (n : ℕ) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.exp n)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison and paired rows

We need pressure comparison only up to o(1), uniformly over admissible
pairs of prices. This file also states the paired-rows cancellation law
(`PairedLaw`). Paired rows are used in the two-sided product rule of the
certificate argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace LocalData

open Filter

variable {K : Type} [Field K] {p : ℕ}

/-- Comparison of the left side (thermal pricing) with the right
side (cold pricing), up to an error o(1) as t → ∞ uniformly in
admissible prices. -/
def Rel (D : LocalData R K p) (f g : Pricing R K → ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ P H, D.Admissible t P H → f P t ≤ g H t + ε

/-- Pressure comparison on an individual system and weight. -/
def Balanced [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  D.Rel (fun P t => T.press P t w) (fun H t => T.press H t w)

/-- Pair with weight e(-uv). -/
def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.phase 0 (-Signal.var (.inr false) * Signal.var (.inr true))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Cancellation law for paired rows. The needed specialization of ERH
"Paired rows", stated directly in the direction needed for pressure
comparison: an auxiliary pair may be adjoined during such comparisons.
-/
class PairedLaw : Prop where
  cancel {R K L X : Type} [CommRing R] [Field K] [CharZero K]
    [Finite X] [Finite L] {p : ℕ} [Fact p.Prime]
    {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    D.Balanced (T.paired A J B) (D.pairedWeight w) → D.Balanced T w

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Law
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Envelope comparison using tag certificates

Statement of the local comparison from ERH "Comparing arbitrary masks"
in the form we need. We state just the following case:
* two mask families on the same signals;
* full coverage (no discrepancy integral), for each index rather than
  grouping by signal; with a strict margin to each certified profile.

We don't have to assume pressure finiteness. Only masks on the thermal
(left-hand) side need profile negative at the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Coverage for one signal z. Suppose `max(0,g)` is already available.
This condition lets us additionally cover `f`, in the thermal-to-cold
comparison. The excess must be paid for, point by point, by some tag;
allow a finite list of tag witnesses, each with its own positive
margin δ. -/
def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)

/-- Compare normalized pressures of two mask families. Subject to
the coverage criterion, thermal pressure with the plus masks is no
higher than cold pressure with the minus masks (asymptotically). -/
class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Cover
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From tag coverage to eligible simple masks

For the tag pressure inequality we want masks eligible for a specific
lowering `n * β`. We advance the construction of those masks out of the
coverage witnesses `LocalData.TagCover`, over a system that has the
minus profiles available. Their profiles will be
* high enough to give access to the plus profiles via reads, and
* low enough that lowering makes them free (under an existing read).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Pressure.Exchange

variable {R K L X : Type} [CommRing R] [Field K]

namespace LocalData

variable {p : ℕ}

/-- The mask lowered according to its tag. -/
abbrev lower (D : LocalData R K p) (F : SimpleMask) (n : ℕ) : Mask :=
  F.mask.shift (-(n * D.beta))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Transpose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transposing blocks of degree legs

We permute freshly appended row legs with freshly appended tap legs. This
file is concerned with degree reindexing, independent of coefficients.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open Graded

variable {X I Y J : Type}

/-- Swap the freshly added rows and taps. -/
def swap : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg (X ⊕ J) (I ⊕ Y) :=
  split.trans ((AddEquiv.prodCongr (.refl _) (.prodComm ..)).trans split.symm)

@[simp] lemma swap_block (d : Deg X I) (r : Y →₀ ℕ) (s : J →₀ ℕ) :
    swap (split.symm (d, r, s)) = split.symm (d, s, r) := by
  simp only [swap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

@[simp] lemma swap_x (e : Deg (X ⊕ Y) (I ⊕ J)) (x : X) :
    (swap e).1 (.inl x) = e.1 (.inl x) := rfl

@[simp] lemma swap_i (e : Deg (X ⊕ Y) (I ⊕ J)) (i : I) :
    (swap e).2 (.inl i) = e.2 (.inl i) := rfl

@[simp] lemma swap_y (e : Deg (X ⊕ Y) (I ⊕ J)) (y : Y) :
    (swap e).2 (.inr y) = e.1 (.inr y) := rfl

@[simp] lemma swap_j (e : Deg (X ⊕ Y) (I ⊕ J)) (j : J) :
    (swap e).1 (.inr j) = e.2 (.inr j) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Phase
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra of phases

Lemmas here are purely formal power series identities. We never need
analytic convergence of weights.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}

namespace Signal

/-- A signal vanishes at rows = 0 (for every label). -/
def Vanishes (x : Signal R L X) : Prop :=
  ∀ l, MvPolynomial.constantCoeff (x l) = 0

end Signal

namespace LocalData

open PowerSeries

variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)

/-- Evaluate a signal at a label, as a series over K. -/
def image (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map D.φ))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Sides
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchanging rows with taps

This file prepares the two sides of the exchange and demonstrates
the transposition identity: a mask with one tap and rows indexed by Y
turns into one row, taps indexed by Y and an exponential phase in the
weight. The coefficients agree up to legwise diagonal maps. No
positions, intercepts, absolute values etc. are needed for the
identity itself. We give formulas connecting the scores in terms
of the intercepts on both sides.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/-- Phase e(s^n z U) for the new row U. -/
def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))

/-! ## Diagonal maps -/

section

variable (n : ℕ)

variable [Fintype Y]

/-- Exchange factor on the phase side; multiply by this factor to
return to mask coefficients. -/
def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹

end

/-! ## Comparing arrays -/

variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)

/-- The mask-side array, at scale t. -/
def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)

/-- The phase-side array. -/
def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)

open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

attribute [local implicit_reducible] addTap addTaps addRows maskSide phaseSide Bose.map

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Law
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Statement interface: mask theorem

This file records the mask theorem (`r:masks`). The bundled laws cover
both genuinely masked reads and singleton affine tap additions. The
lower bound does *not* require the hypothesis on an existing read.

As in the paper the bounds also hold in the presence of a background
weight. Signals themselves are always marker-independent here.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- The mask theorem interface, bundling also its imports from Bose theory. -/
class Mask.Law : Prop extends toBoseLaw : Bose.Law where
  /-- Lower cost of a mask: at least its dummy pressure. -/
  lower {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) (z : Signal R L X) :
    T.press P t w + (M.dummy t : EReal) ≤
      (T.mask M z).press P t (BoseWeight.rename Sum.inl w)
  /-- Upper cost of a mask: pay its dummy plus its excess over a read. -/
  upper {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (hg : M.profile 0 < g 0) :
    (T.mask M z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t w + (M.dummy t : EReal) +
        (↑(∫ x, (M.profile x - g x)⁺ ∂bose t) : EReal)
  /-- Upper cost of a single tap: pay its excess over a read. -/
  tap {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (a : Pair) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) :
    (T.addTap a z).press P t w ≤
      T.press P t w + (↑(∫ x, (a x - g x)⁺ ∂bose t) : EReal)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Pressure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The pressure cost of an exchange

* **Cold exchange**: Pressure stays the same (scores also stay
  the same).
* **Thermal exchange**: We may lower all intercepts of the simple
  mask by the charge nβ **and** perform the exchange. Any drop in
  pressure is o(1).

Here β is the rescaled charge per unit. The powers of the marker
in the diagonal maps are crucial: their thermal score pays exactly
for the lowering. Cost also arises from the single-leg exponential
coefficients. To bound this, we use the sublinear growth of their
valuation. As we only need o(1), we can proceed a little differently
from the proof in ERH: perturb one intercept down slightly, using a
continuity bound for changing just one tap, and then bound the total
cost via diagonal maps directly. We thus don't need to reason about
degrees of near-optimal sectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

namespace Pair

/-- When turning a row into a tap or vice versa, negate intercept. -/
def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩

variable (a : Pair)

@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl

@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)

end Pair

namespace LocalData

variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}

/-- Dual of lowered pair, for use with thermal prices. -/
def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual

@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]

open Filter

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Embedding
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applied masks and their universal property

The predicate `M.Applied T j z` expresses that the system `T` has the
rows and taps associated to applying mask `M` to signal `z`, with
rows indexed by `j`. In this file we use it to characterize embeddings
out of `T.mask M z` or `T.masks M z`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Z α : Type} [CommRing R] [Finite α]

namespace Mask

variable (M : Mask)

/-- An occurrence of a mask, possibly with identifications among its side rows. -/
structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)

end Mask

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Axes
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word axes

A sector's view on the degree word is an actual layout. In particular, local
matrices are available as usual for appending such axes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)

/-- Layout for the word only: one word leg per axis. -/
def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_IResAPI
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral restrictions

Analogous to unrestricted `Layout.Res`. Adapting in particular
the transitivity proof of `OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions`.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]

theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Presentation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing, labels and faces

These comparisons can be made directly on sectors. We include the
degenerate case of finite arrays (no degree legs).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

/-- Equivalence on words induced by an additive equivalence. -/
def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Transform
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blocking a local transformation: algebra

Here we start the main comparison lemma of the sector calculus. We take as input
a local transformation `Transform` described by a coefficient kernel (possibly
an infinite sum notation, but with finite contributing support per output entry).
Additionally it may change labels and produce a fresh finite leg over the range
of a function `g`.

For any target sector, we decompose its `m`-th tensor power (with the fresh leg
attached) into a sum of local images of source sectors, indexed by their total degrees.
Degrees are uniformly bounded per letter relative to this fixed target sector;
hence for total degrees we have a linear bound in `m`.

* `Transform.output`: expanded version of the target power.
* `Transform.piece`: the contribution of one source sector.
* `Transform.output_eq_sum`: the decomposition.

Following ERH §8; expresses the "sector comparison" technique via local criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]

structure Transform (v : AbsoluteValue K ℝ)
    (a : Graded K L X I) (b : Graded K L' Y J)
    (η : ℝ) (R Q : Type) [CommSemiring R] where
  φ : R →+* K
  hv : ∀ x, v (φ x) ≤ 1
  f : L → L'
  B : View Plane L'
  hf : B.comap f ≤ a.label.center
  s : Plane
  g : L' → Q
  hl : b.label.center ≤ B ⊔ View.copy s g
  U : L → Deg X I → Deg Y J → Q → R
  hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
    (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2)
  hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite
  hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
    ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j)
  hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η

/-- Sector indices of length `N`, total `d`. -/
abbrev Indices (L : Type) (N : ℕ) (d : Deg X I) := (Fin N → L) × Word N d

namespace Transform

variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}

/-- The extra legs appended to a source sector. -/
abbrev Extra (m n : ℕ) (e : Deg Y J) :=
  (Fin m → Word n e) × (Fin (m * n) → Set.range T.g)

/-- Output indices for a tensor power, including copies. -/
abbrev Dst (m n : ℕ) (e : Deg Y J) := (Fin (m * n) → L') × T.Extra m n e

/-- Target degree at letter `i`. -/
def deg (z : T.Extra m n e) (i : Fin (m * n)) : Deg Y J :=
  let j := finProdFinEquiv.symm i
  z.1 j.1 j.2

/-- The expanded output. -/
def output (m n : ℕ) (e : Deg Y J) (y : T.Dst m n e) : K :=
  ∏ i, if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0

/-- Single-letter summand. -/
def term (z : T.Extra m n e) (i : Fin (m * n)) (l : L) (d : Deg X I) : K :=
  a.coeff l d * T.φ (T.U l d (T.deg z i) (z.2 i))

/-- The output contribution from one source total degree. -/
def piece (m n : ℕ) (e : Deg Y J) (d : Deg X I) (y : T.Dst m n e) : K :=
  ∑ᶠ x : Indices L (m * n) d,
    if T.f ∘ x.1 = y.1 then ∏ i, T.term y.2 i (x.1 i) (x.2 i) else 0

/-- Possible nonzero contribution. -/
def Live (m n : ℕ) (e : Deg Y J) (d : Deg X I) : Prop :=
  ∃ (z : T.Extra m n e) (x : Indices L (m * n) d), ∀ i, T.term z i (x.1 i) (x.2 i) ≠ 0

/-! ### Comparing expanded output and target tensor power -/

/-- Append to labels their specified copies, letterwise. -/
def attach (x : Fin m → Indices L' n e) : T.Dst m n e :=
  let a i := let j := finProdFinEquiv.symm i; (x j.1).1 j.2
  (a, fun j => (x j).2, fun i => ⟨T.g (a i), ⟨_, rfl⟩⟩)

end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Law
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principle of phase reduction along a certificate

This file gives the interface. We use `Good` to express resilience of
the hot ≤ cold pressure bound, so that we can do the reductions for
one factor at a time. Intuitively a good weight is one constructed from
factors which can be reduced to integral factors at negligible cost. We
capture this semantically, not by keeping track of a derivation tree,
and universally — to allow adjoining masks and paired rows.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

section
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/-- A weight integral at all hot prices under consideration. -/
def Integral (D : LocalData R K p) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃t P H⦄, D.Admissible t P H → ∀ l, IntegralSeries P.v (w l)

/-- A weight for which the desired pressure bound holds, even in larger
systems and after insertion of arbitrary integral factors.

See `Good.one`, `Good.rename` and `Good.balanced` in `Tag.Good`. -/
def Good [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃v : BoseWeight K L Y⦄, D.Integral v →
      D.Balanced U (BoseWeight.rename e w * v)

end

/-- Phase reduction: can multiply a good weight by a phase from a tag
certificate with a matching test signal. The margin must be uniform in
momentum. A zero constant term in the test ensures that no formal marker
is needed. -/
class PhaseLaw : Prop where
  phase {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
    {w : BoseWeight K L X} (hw : D.Good T w)
    {n : ℕ} {x y : Signal R L X} {f g : PL} (hx : T.Tag p n x f) (hn : n ≤ p)
    (hy : T.Tapped y g) (hy0 : ∀ l, MvPolynomial.constantCoeff (y l) = 0)
    (gap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, n * D.beta + δ ≤ f P + g (-P)) :
    D.Good T (w * D.phase n (x * y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Rescale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rescaling rows

Suppose we multiply each row variable by a nonzero scalar, and every
tap polynomial scales by some nonzero scalar too. The pressure is
unchanged if we

* act on the **weight** (not taps) by this row substitution,
* increase each pair intercept (rows and taps alike) by scale times
  the log absolute value of its scalar.

This follows from diagonal sector laws. We'll use it to implement the
marker charge calculation on paired rows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K]

/-- Increase the intercept by the cost of a scalar. -/
@[expose]
def Pricing.adjust (P : Pricing R K) (t : ℝ) (a : K) (J : Pair) : Pair :=
  ⟨J.site, J.b + Real.log (P.v a) * t⟩

@[simp]
lemma Pricing.adjust_one (P : Pricing R K) (t : ℝ) (J : Pair) :
    P.adjust t 1 J = J := by simp [adjust]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Separate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating phases

In the paired system we can replace

    e(S^(a+b) x y) e(-uv)

with

    e(-uv) e(S^a x v) e(S^b y u)

without changing pressure, if the row translations are available:
taps of `x` at u's pairs and `y` at v's pair, with intercepts
improved by `a β` and `b β`, respectively.

First scale u by `S^a` and v by `S^b` (in the weights) and do
the corresponding intercept adjustments, increasing intercepts by
`a β` and `b β` for thermal, zero for cold.

Now translate the scaled u by `-x` and v by `-y` in the first
scaled expression to obtain the second. This translation is with
integral signals, and preserves pressure thanks to the taps.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

namespace LocalData

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)

local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- Weight with two separated phases. -/
@[expose]
def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a (ι x * V) * D.phase b (ι y * U)

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Valid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semantic invariant of a certificate

We will show a certificate implies validity: whenever paired with a test
signal at a suitable tapped profile, its phase can be inserted into any
good weight, obtaining a balanced weight. This implies even that the new
weight is good, by quantifying over tests also in larger systems.

Here we prove the easy rules (all but maximum, tap, read and two-sided
product).
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}

/-! ## Test signals -/

/-- Suitable for testing a tag n with profile f. -/
def Test (D : LocalData R K p) (T : Bose R L X) (n : ℕ) (f : PL)
    (η : Signal R L X) : Prop :=
  η.Vanishes ∧ ∃ g, T.Tapped η g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)

/-! ## Validity -/

variable [CharZero K] [Finite L]

/-- A signal x with tag n and profile f satisfies the phase conclusion in
all extensions. -/
def Valid (D : LocalData R K p) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃η⦄, D.Test U n f η →
      ∀ ⦃w⦄, D.Good U w →
        D.Balanced U (w * D.phase n (Signal.rename e x * η))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_ProductFormula
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic price interface

## Main definitions

* `ColdPrice.ProductFormula` is the product formula property for one cold price
  over the algebraic closure. The main existence theorem of this
  chapter produces such a price.
* `Price.LocalProductFormula` is an intermediate existence statement for finite
  number fields inside `ℂ` containing `i`.

## Comparison to the TeX

See r:input. As in the TeX the cold price is chosen once for all tensors.
Here the product formula property is stated in a *strengthened* form: the thermal
samples too are over the algebraic closure, and the estimate directly
references samples rather than a supremum. Samples can depend on every
parameter of the estimate, in particular the test tensor; but then
satisfy a uniform condition (upper bound by the cold price on every
locally integral tensor).

Two presentational differences:

* Explicit field embeddings into the algebraic closure, rather than
  working with literal subfields;
* Only **integral** test tensors, truncated to **finite** sums.

This suffices. Indeed, the form with genuinely infinite sums and arbitrary
tensors reduces to it by monotone convergence and clearing denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

variable {A : Type} [Field A]

def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Arch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instProperSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.apply_diag _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.baseChange_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.coe_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_div _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_mul _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_pow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.component_zpow _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.orderOf_toChar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.restrictTo_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.block_packs _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.extend_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.map_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.Place.resEmb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.comap_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.inf_mem_places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor
open NumberField

variable {K X Y I : Type} [Field K]

section

variable (v : InfinitePlace K)

@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]

@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]

lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]

lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩

lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]

end

variable [NumberField K]

lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]

lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_BlockRestrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing versus blocks: integral versions

A shared control label permits us to combine restrictions by multiplexing.
In the other direction, if disjoint blocks can yield a common resource,
we can restrict their sum to obtain it tensored with a shared label.

Modified ports from
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` (`res_sum_shared`)
and `OAI.NumberTheory.Transcendence.Tensor.Flat.Profile` (`Block.extract`);
see those sources for further credits.
Main modification: keep the restricting kernels over a coefficient subring.
-/

noncomputable section

variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]

open OAI.NumberTheory.Transcendence.Tensor

variable {s : Finset S} {L : Layout S X} {M : Layout S Y}

/-- Given integral restrictions of a fixed tensor, tensoring it
with a control label lets us integrally restrict to the sum. -/
lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))
  -- Each site uses its shared input to choose the local kernel.
  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl

/-- Multiplex integral restrictions of blocks to a common tensor. -/
lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  -- Local detector of block e(j), used to mask the kernel for output j.
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- On block i, we only output j if e(j)=i, at each site.
  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine OAI.ite_eq_right ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [OAI.ite_eq_left (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Soft
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

/-! ## Logarithm -/

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

/-! ## Scaling -/

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

/-- Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

attribute [local simp] scaleBot_coe

@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

/-- Exponential transform of a soft maximum at nonzero width. -/
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]

/-- Cost of soft maximum on identical entries. -/
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _

/-- Grouping law. -/
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl

/-- Like `Fintype.prod_sum`. -/
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  · -- Independent maxima can be taken simultaneously.
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)

/-! ## Continuity -/

noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

@[fun_prop] lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

@[fun_prop] lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

scoped instance instContinuousAddWithBotReal_solutions : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      fun_prop
    simpa [← expBot_add] using h

/-- Continuity of the soft maximum in all entries, at fixed nonnegative width. -/
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Global model -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

namespace Tower

variable {I : Type} {F : I → Type} [∀ i, Field (F i)]

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}

variable {K : Type} [Field K] [NumberField K]

variable [∀ i, NumberField (F i)]

/-- Stagewise thermal sample, place included. -/
abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w

end Tower

open Tower

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩

lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]

end Push
end

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Direct
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

open scoped Classical in
lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Cost
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The cost

For a cold price H and nonarchimedean absolute value v,
the raw cost of a tensor is H plus the log max v-norm.
It is a flexible price for v.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)

/-- Logarithm of supremal absolute value among entries (finite format). -/
def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))

variable [Finite X] [Finite Y]

lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x

omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h

omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one

lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)

lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)

lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)

lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x

variable {v} (hv : IsNonarchimedean v)
include hv

lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)

lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

/-- A raw tensor. -/
structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K

attribute [instance] Raw.finite

variable {r s t : Raw K S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩

def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl

def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)

lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left

lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩

def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

end Raw

/-- Object (modulo local permutations, or both zero). -/
def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)

def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)

abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)

lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _

lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _

instance instOneObj : One (Obj K S) := ⟨(Raw.one K S).obj⟩

instance instMulObj : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)

@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

/-! ### Restriction -/

/-! ### Wires and labels -/

/-! ### Base change -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Minorant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a multiplicative minorant

Given any flexible price and any positive width, we impose the soft sum
inequality at that width, obtaining a new flexible price below the original
one. Moreover we can control the loss at one specified tensor: whatever
saving the new price sees on it, we can realize that saving asymptotically,
by decomposing powers of the tensor and applying the soft sum bound to the
original prices of the pieces.

First take the subadditive envelope (in exponential units). Then extract
a multiplicative eigenvector in its orbit cone for tensor product. The
required inequalities work because they hold throughout the orbit (not
just for the envelope itself).

The proof uses the Schanuel extraction lemma `OrbitCone.extract`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

-- Convert from log units to exponential units (at some positive width).
def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)

lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]

lemma expW_zero (w) : expW w 0 = 1 := by simp [expW]

lemma expW_bot (w) : expW w ⊥ = 0 := by simp [expW]

lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]

lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _

lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _

lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))

/-! ## Envelope -/

/-! ## The multiplicative minorant -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Height_Amp
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying a two-term expansion

Suppose our tensor is `E + Z` where `E` is small and `Z` cheap.
Split its `n`th power according to the number of factors Z:
the low part remains small, the high part remains cheap.

Binary expansion with price and local size estimates: compare
`OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion`.
We use natural logarithms, consider all finite places and split by a threshold.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real

/-- Price cost of a binary sum. -/
@[expose] def toll (s : Finset Plane) : ℝ := Flat.width s * log 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Joint_Cut
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

variable (v : AbsoluteValue K ℝ)

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Geometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]

end Frame

/-- A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

/-- Chain with a length budget. -/
inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

end Frame

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Joint_Split
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting priced landscapes, and joint placement convexity

Main result: `Price.real_between`. We establish `Splits` (see `Joint.Coupling`)
for *billable* landscapes: normalized prices attained by tensors with
fixed sites (`S`) and moving sites (`M`).

* `splits`: amplify via tensor powers, split off leg `i`, and apply
  `split_step`. Amplification absorbs the folding cost (`W s * log 2`).
* `split_step`: boundary slopes follow by the movement bound (`pull_self`);
  otherwise apply the exterior decomposition `cut`. Since folding has
  small cost on the chosen scale, one summand retains high price at the
  target placement, so furnishes the new landscape.
* `HasCut.expensive`, `HasCut.pull`: the cut bounds precisely supply both
  branches of the pull inequality on that summand. If it uses the shift
  with the given sign, we get the option of pulling the moving leg to the
  endpoint `b`; with the opposite sign we can pull to `a`. Either outcome
  suffices for coupling.
* Thus joint convexity of price follows from `Splits.joint`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical

variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}

variable {X : Type} [Finite X]

variable [DecidableEq S]

include p in
lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a

open Function

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory
open scoped Classical

lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width, width, dite_eq_left hs, dite_eq_left (hs.image _), mul_left_comm a,
    ← integral_const_mul a]
  simp only [Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_right]

end OAI.NumberTheory.Transcendence.Tensor.Flat

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Homogeneity of the soft maximum under positive scaling. -/
lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha.le).map_sup (scaleBot_bot a)
  rw [soft, soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot]
  simp only [scaleBot_scaleBot, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Tangent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold price on residue tensors

See the paper at `r:residue`. Put integral tensors over an auxiliary ring R mapping to
the priced field. We take the positional tangent price at total collapse,
including on tensors reducing to zero: there the limit exists and equals bottom.
The folding rule then forces this limit to descend to residue tensors. Indeed,
adding the difference of two lifts can only decrease this limit (pass to the
limit in the soft fold bound). The price rules hold on residue tensors by
taking appropriate lifts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

variable {R K F : Type} [CommRing R] [Field K] [Field F]

namespace Residue

variable {X Y : Type}
  [Finite X]
  [Finite Y]
  (L : Layout Plane X)
  (T : X → R)

/-! ## Rate, monotonicity, and tangent limit -/

/-! ## Limit respects folding, hence factors through the residue map -/

variable {I : Type} [Fintype I]

lemma soft_pair_bot (w : ℝ) (f : Fin 2 → WithBot ℝ) (hf : f 1 = ⊥) :
    soft w f = f 0 := by
  by_cases hw : w = 0
  · rw [hw, soft_zero, show Finset.univ = ({0,1} : Finset (Fin 2)) by decide]
    simp [hf]
  apply scaleBot_injective (inv_ne_zero hw)
  apply expBot_injective
  simp [expBot_soft hw, Fin.sum_univ_two, hf]

/-! ## Cold price rules -/

end Residue

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_BandOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operations on bands

Single-interval bands and positive rescaling by division. These are used in
choosing the frequency bands for low signals.
-/

section
noncomputable section

open Set Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

section Single
variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

/-- Band consisting of a single interval `[a, b]`. -/
def single (ha : 0 < a) (hab : a < b) : Band where
  intervals := {(a, b)}
  pos := by simpa using ha
  lt := by simpa using hab
  separated := by simp

@[simp] lemma card_single : (single ha hab).card = 1 := by simp [card, single]

@[simp] lemma carrier_single : (single ha hab).carrier = Icc a b := by simp [carrier, single]

@[simp] lemma logLength_single : (single ha hab).logLength = log b - log a := by
  simp [logLength, single]

end Single

section Div

variable (B : Band) {k : ℝ} (hk : 0 < k)

/-- Band rescaled by division by `k`; set `{x | k * x ∈ B.carrier}`. -/
def div (hk : 0 < k) : Band where
  intervals := B.intervals.image fun i => (i.1 / k, i.2 / k)
  pos i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact div_pos (B.pos i hi) hk
  lt i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact (div_lt_div_iff_of_pos_right hk).mpr (B.lt i hi)
  separated i hi' j hj' h := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    simpa [div_le_div_iff_of_pos_right hk] using B.separated i hi j hj (by rintro rfl; exact h rfl)

@[simp] lemma card_div : (B.div hk).card = B.card :=
  Finset.card_image_of_injective _ (div_inj hk)

@[simp] lemma logLength_div : (B.div hk).logLength = B.logLength := by
  simp only [logLength, div, Finset.sum_image (div_inj hk).injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [log_div ((B.pos i hi).trans (B.lt i hi)).ne' hk.ne', log_div (B.pos i hi).ne' hk.ne']
  exact sub_sub_sub_cancel_right _ _ _

lemma mem_carrier_div {x} : x ∈ (B.div hk).carrier ↔ k * x ∈ B.carrier := by
  simp [mem_carrier, div, mem_Icc, div_le_iff₀' hk, le_div_iff₀' hk]

lemma Fundamental.div {B : Band} {r k : ℝ} (h : B.Fundamental r) (hk : 0 < k) :
    (B.div hk).Fundamental r := by
  refine ⟨?_, by rw [logLength_div, h.length]⟩
  intro x hx
  obtain ⟨n, hn⟩ := h.covers (k*x) (mul_pos hk hx)
  exact ⟨n, by rwa [mem_carrier_div, ← mul_assoc]⟩

end Div

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Frob
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

variable (K)

/-- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Statement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Rounding statement for the prime excess (lines 920–1011). It converts excess relative to a
smooth **subprobability** on lifts into excess on a single fundamental domain for *all* scales
in the dilation band, even after trimming.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

/-- Smoothed excess. Only count primes in a slightly smaller window than the one available for
the desired rounded fundamental domain. No support or exact normalization requirement on
`W`: missing probability can be assigned arbitrarily. -/
def Smoothed (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p, w p *
        (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s)
        else 0)

def RoundStatement : Prop :=
  ∀ q J : ℕ, 1 < q → 100000 ≤ J →
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
        (∀ p, 0 ≤ w p) →
        (∀ p, w p ≤ log p.val / p.val) →
        Smoothed b m q H d w →
        ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Select_Statement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted excess: selection statement
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped ComplexConjugate

/-- The weighted excess lemma (a:weighted in the manuscript), with parameters specialized for
rounding on regular bands, for any family with the finite Gaussian explicit formula.

* `w g` is the prime weight including the log factor.
* `r g` is the family of residues.
* The hypotheses include that at a real pole strictly between 1/2 and 1 the residues
  sum to zero (as in a:realclass), and that there is some off-line pole (real or complex)
  in this family.
* As in the paper the conclusions concern a Lipschitz weight (we only need a
  *sub*probability, using a cutoff in the sum). We require the excess on a whole band
  of dilations at each sufficiently large scale, with one choice of `g` working for all
  these scales.
-/
@[expose] def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Target
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From zeros to prime excess

Statement interface. For the proof see `Primes.Theorem`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter

/-- Prime excess lemma needed for the main argument (cf. Lemma a:target).

Here we select the top field; `q` can be any prime;
split/principal hypotheses are not needed until we do arithmetic with digits, and
primes for that purpose are supplied separately (see `HasDigitPrimes`).
Frequency in `Scale.large` means arbitrarily large scale with fixed parameters including `q`;
see `Primes.Scale` for our exponents, regularity, and asymptotic conventions.
`Chebotarev` is the qualitative input also needed for the same field in the boost step. -/
def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Pad
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A finite padding group for the integer split

Given a value `x` of log width at most `h`, write `x = rep g + (x - rep g)` for
each element `g` of a finite group `G`. The second piece still ranges in an
alphabet scarcely larger (in ratio) than `G`. Meanwhile
reducing the identity into `G` produces all two-share decompositions
of the reduction of `x`, each once.

This file isolates the lattice bounds of "An exact split in the integer lattice".
Our `Q` is taken sufficiently large depending on the field and serving also as
a size parameter, so we can use guards on the scale of `500 log Q` and use uniform bounds.
-/

noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

section

/-- Bounded width pad with a small-loss alphabet. -/
structure Pad (K : Type) [Field K] (Q h : ℝ) where
  /-- small alphabet (group) -/
  G : Type
  /-- large alphabet -/
  H : Type
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteH : Finite H]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g
  /-- encoding of the second piece -/
  tag : 𝓞 K → H
  tag_inj {x y : 𝓞 K} {g g' : G}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : tag (x - rep g) = tag (y - rep g')) :
    x - rep g = y - rep g'
  log_G : log (Nat.card G) ≤ Q ^ 6
  log_H : log (Nat.card H) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)

attribute [instance] Pad.groupG Pad.finiteG Pad.finiteH

instance instNonemptyH {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Nonempty P.H :=
  ⟨P.tag 0⟩

end

/-! ## The two alphabets -/

/-! ## Parameters -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Splitting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer splitting theorem: statement

Exact additive bin decomposition, with holding cells and width bounds.
Uniform over previously existing data in the centered label tensor.
-/

section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

/-- The specification of a binary gate for cells `A,B`. -/
abbrev Binary (K : Type) [Field K] (Q : ℝ) (A B : Cell) : Prop :=
  ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q ^ 4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Can S (1 / Q ^ 160) fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ A) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ B) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Walls for binary splits

As in the manuscript we use pointed triangles, with long axial and
shorter transverse directions. For normal `n` of a halfspace, we want
support *outside* the halfspace (also on boundary), so place two tips
in the `-n` direction with opposite transverse shifts.

The width-defect estimate at the heart of the fan split is proved
using a second difference of norm. This avoids explicit arc estimates.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Cell

def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)

def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]

def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -NormedSpace.normalize v

def transverse (Q : ℝ) (v : Plane) : Plane :=
  (3 * Q ^ 10) • perp (NormedSpace.normalize v)

/-- Wall for the halfspace with (inner) normal `v`. -/
def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)

/-! ## Support -/

/-! ## Width defect -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Pages
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared sites of two pages of the plane

Definitions for ERH manuscript, Chapter on reflection by a controlled permutation
(`t:mirror`). Two abstract copies of the plane called *pages* are identified along a finite
set of *controls* in the closed lower half-plane; the mirror argument forces distance 2
between the two copies of `tip`.

Internally to the mirror proof we use `OAI.NumberTheory.Transcendence`'s `TensorPrice.Price`, in *bits* rather than
the manuscript's *nats*. Thus a wire binary diagonal has price equal to the distance.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Sites of the two pages glued along `S`. -/
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}

/-- First page inclusion. -/
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x

/-- Second page inclusion. -/
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩

/-- Common retraction, folding the two pages onto one. -/
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val

variable {S : Finset Plane} {x : Plane}

@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl

@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl

/-- Site whose two copies are to separate maximally. -/
def tip : Plane := !₂[0,1]

@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]

@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]

@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Geometric assumptions on the controls for the first stage of the mirror argument
(achieving distance 2 at `tip`). -/
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_CapacityContraction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contracting a restriction at a new site

In extending a plane price by one site (named `none`) we have to ensure consistency
with all restrictions. A restriction from any tensor to a tensor supported on the
old sites factors through a contraction at the new site. When the input is a product of
a diagonal on `none` plus the control sites, and a wire from `none` to `tip` (along with
an arbitrary bystander on old sites), each such contraction is exactly a controlled
vector tensor (with bystander).
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

section Controlled

variable (S : Finset Plane) (m d : Type)

def controlLayout : Layout Plane ((S → m) × d) :=
  (Layout.shared Subtype.val m).prod (Layout.atom tip d)

/-- Permute the formats to expose `none`. -/
def exposeEquiv (X : Type) :
    ((X × (Option S → m)) × (d × d)) ≃
    (m × d) × (X × ((S → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl

end Controlled

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_CapacityVertical
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From upward steps to a vertical bound

We do the calculus part of the controlled vectors geometry. For the squared
distance to an outer point, it suffices that at each upper-half-plane point there's
a symmetric pair of tilted horizontal steps on which the average doesn't decrease.
Differentiating forces upward derivative nonnegative, hence quantitative gain a
unit above by CAT(0).
-/

noncomputable section

open MeasureTheory Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/-- There are upward directions with no drop on average at `a`. -/
@[expose] def UpSteps (g : Plane → ℝ) (a : Plane) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    g a + g a ≤ g (a + δ • !₂[1, ε]) + g (a + δ • !₂[-1, ε])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Data
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror geometry

Geometric data of ERH manuscript Theorem `t:mirrorbound`.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Holding sets `K₀ ⊆ K₁` and controls `S`, with mirror cutoff `T`.
We express support inequalities by elementary inner products, using finiteness of the sets.
`zero_cone` together with `origin` means `K₀` has support zero in this cone.
`same_support` with `subset` means the holding sets have equal support in that cone. -/
structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Spec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror bound statement

Interface for the input from ERH manuscript `t:mirrorbound`. We will establish a limit lower
bound in the proof, but expose just the eventual lower bound needed for the digit theorem.
We use a coarse tail estimate (4/T) and allow a further (1/T) loss in going to sufficiently
many finite lanes.
-/

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Independent diagonals with `Y` on `K₁` and the permutation `π` on `S`. -/
def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

/-- Mirror bound in the form used downstream. -/
def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

/-- Site s can read the label j of a piece of ∑ tⱼ: the pieces
are locally disjoint. (As in Tensor.Flat.Profile.Block.) -/
def Reads {J : Type} (L : Layout S X) (t : J → X → K) (s : S) : Prop :=
  ∀ j k x y, t j x ≠ 0 → t k y ≠ 0 → L.rel s x y → j = k

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistSpec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The twist price laws

Interface between the algebraic analysis of the twist (§ "The price of a
permutation") and the geometric unfolding argument.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology

variable {A : Type}

/-- Diagonal sites: old label at `a` (on page 1), also at `b` (on page 2). -/
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Presentation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing the revealed tensor as the twist

Connect the presentations of the tensor in Theorem `t:mirrorbound`: prices via the
views of the central labels, and the explicit raw tensor given by twisting. We work
in nats here.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane}

local notation "word" => Fin n → ZMod q
local notation "perm" => Equiv.Perm (Fin n)

/-- Place the labels into the explicit tensor coordinates. -/
def place (S K₁ : Finset Plane) (p : word × perm) :
    (Option K₁ → word) × (S → perm) :=
  (fun i => i.elim (permuted p) (fun _ => p.1), fun _ => p.2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Strip
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unfolding the strip

Metric part of the ERH manuscript unfolding argument (following Lemma `t:unfold`).
We shorten the proof by applying convexity of *difference of squared distances*
directly in planar coordinates, separately on each page.

For the local-to-global step propagating equality from an interior point,
we use a short adaptation (modified here) of the calculation in the original antipodal lemma
for a global short map.
Here the bound is only on the strips.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel CAT
open AffineMap Set Filter Topology
open scoped unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Vertical reflection (across the horizontal axis). -/
def reflY : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖!₂[x 0, -x 1]‖ = _
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

@[simp] lemma reflY_zero (x : Plane) : reflY x 0 = x 0 := rfl

@[simp] lemma reflY_one (x : Plane) : reflY x 1 = -x 1 := rfl

@[simp] lemma reflY_symm : reflY.symm = reflY := rfl

@[simp] lemma reflY_reflY (x : Plane) : reflY (reflY x) = x := reflY.left_inv _

/-- Vertical strip cut out by the control interval on the axis. -/
def vertical (a b : ℝ) : Set Plane := {x | x 0 ∈ Icc a b}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistShuffle
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers with lanes shuffled

The payload of a twist is a tensor power, but with lanes independently
permuted at each site. We implement these permutations for arbitrary
layouts. Importantly the *same* restriction applies before and after
shuffling: the restriction kernel for a power can be constructed to
respect all independent lane permutations.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {S T N X Y : Type} (L : Layout S X) (M : Layout S Y)

abbrev repeated (L : Layout S X) (N : Type) : Layout S (N → X) :=
  Layout.pi (fun _ => L)

/-- Pull a sequence of coordinates back through a site-dependent lane permutation.
Lane `n` receives its `s`-component from lane `π s n`. -/
def pullLanes (π : S → Perm N) (x : N → X) : N → X :=
  fun n => (L.glue (x n) (fun s => x (π s n))).choose

lemma pull_rel (π : S → Perm N) (x : N → X) (s : S) (n : N) :
    L.rel s (pullLanes L π x n) (x (π s n)) :=
  (L.glue (x n) (fun s => x (π s n))).choose_spec s

lemma pull_const (σ : Perm N) (x : N → X) :
    pullLanes L (fun _ => σ) x = x ∘ σ :=
  funext fun _ => L.separate fun _ => pull_rel L _ _ _ _

lemma pull_one (x : N → X) : pullLanes L 1 x = x := pull_const L 1 x

lemma pull_pull (π σ : S → Perm N) (x : N → X) :
    pullLanes L π (pullLanes L σ x) = pullLanes L (σ * π) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel L π _ s n)
    (L.trans (pull_rel L σ x _ _) (L.symm (pull_rel L (σ * π) x s n)))

/-- As an equivalence. -/
abbrev pullEquiv (π : S → Perm N) : Perm (N → X) where
  toFun := pullLanes L π
  invFun := pullLanes L π⁻¹
  left_inv x := by rw [pull_pull, mul_inv_cancel, pull_one]
  right_inv x := by rw [pull_pull, inv_mul_cancel, pull_one]

variable {K : Type} [Field K] [Fintype N]

/-- Payload of a lane-shuffled tensor power. -/
def shuffle (t : X → K) (π : S → Perm N) : (N → X) → K :=
  fun x => ∏ n, t (pullLanes L π x n)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistForm
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisted tensor on the plane

For a tensor `U` on two pages and any list of permutations `π`, take
a lane-shuffled power for each member of the list (shuffling at the
second-page unshared sites), then tag by list position on the controls.
Place on the plane.

Here we give the algebra underlying `t:twist`, in particular
* page factors: a tensor factor on either page contributes a plain
  tensor power; for the second page this uses a controlled permutation
  to undo the twist;
* relative permutations: grouping pairs of list choices by their
  relative permutation;
* lane change and block sums.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N I : Type} [Field K] {S : Finset Plane}

/-- Control sites. -/
abbrev ctr (S : Finset Plane) : S → Plane := Subtype.val

/-- Apply a permutation at second-page unshared sites only. -/
def action (S : Finset Plane) (σ : Perm N) : Pages S → Perm N :=
  Sum.elim (fun _ => 1) (fun _ => σ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Batch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Radial probe profiles and requests (ERH, Definition `t:probe-def`). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {q : ℕ} {E : Type}

/-- Bounded nonnegative PL profile vanishing near zero. -/
structure IsProbe (f : PL) : Prop where
  nonneg : ∀ P, 0 ≤ f P
  bounded : ∃ c, ∀ P, f P ≤ c
  vanishes : ∀ᶠ P in 𝓝 0, f P = 0

/-- Probe lists are represented as sets (finite for the purposes of cost).
The primitives use sets so that adding a probe twice is
the same request predicate up to set equality. -/
abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)

/-- Request that every component of vector signal `x` is probed at profile `f`. -/
def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)

/-- Batch of genuine probes. This is the hypothesis for costs to apply. -/
structure Good (X : Batch q E) : Prop where
  finite : X.Finite
  probes : ∀ z ∈ X, IsProbe z.2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite reads in sectors

Lifting the baseline lower bound for a finite read up to pressures,
as used for `t:prules` part (3).
In one sector (from `n` copies with fixed degree totals) we perform the
`n` reads as a single vector read; the baseline therefore scales by `n`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]

/-- Add a finite read to the label system. -/
@[expose] def read (a : Graded K L X I) (z : L → G)
    (s : ι → Finset Plane) : Graded K (Shares ι z) X I where
  label := a.label.read z s
  row := a.row
  tap := a.tap
  score := a.score
  coeff l := a.coeff l.base

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Depth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

/-- A depth model on signals over labels `E`, for prime `q`. The rules
are all lower bounds for depth. `v.mono h` / `v.add w` etc. are available
for `v`, `w` proofs of `Has`. Note `mul`, `pow` are hypotheses here: they
need not be obvious from the algebraic structure. -/
structure Depth (q : ℕ) (E : Type) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (ZMod q) A]
  [nontrivial : Nontrivial A]
  /-- Interpret a genuine signal in this model. -/
  ι : (E → ZMod q) →ₐ[ZMod q] A
  /-- `Has x f`: signal `x` has depth at least `f`. -/
  Has : A → (Plane → ℝ) → Prop
  zero (f) : Has 0 f
  bottom (x) : Has x 0
  mono {x f g} : Has x f → (∀ P, g P ≤ f P) → Has x g
  sup {x f g} : Has x f → Has x g → Has x (fun P ↦ max (f P) (g P))
  add {x y f g} : Has x f → Has y g → Has (x + y) (fun P ↦ min (f P) (g P))
  smul {x f} : Has x f → ∀ c : ZMod q, Has (c • x) f
  mul {x y f g h} : Has x f → Has y g →
    (∀ U V, h (U + V) ≤ f U + g V) → Has (x * y) h
  pow {x f} : Has x f → ∀ j : ℕ, Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
  /-- Split a genuine signal adding two PL penalties to its current depth,
  so long as at each point at least one penalty is nonpositive. -/
  split {x f} : Has (ι x) f → ∀ g h : PL, (∀ P, min (g P) (h P) ≤ 0) →
    ∃ y, Has y (fun P ↦ f P + g P) ∧ Has (ι x - y) (fun P ↦ f P + h P)

namespace Depth

attribute [instance] ring algebra nontrivial

variable {q : ℕ} {E : Type} {d : Depth q E}

instance instCharPAOfFactPrime [Fact q.Prime] : CharP d.A q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) d.A).injective q

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem mono (v : d.Has x f) (h : ∀ P, g P ≤ f P) : d.Has x g := d.mono v h

theorem sup (v : d.Has x f) (w : d.Has x g) : d.Has x (fun P ↦ max (f P) (g P)) := d.sup v w

theorem nonneg (v : d.Has x f) : d.Has x (fun P ↦ max (f P) 0) := v.sup (d.bottom _)

theorem add (v : d.Has x f) (w : d.Has y g) : d.Has (x + y) (fun P ↦ min (f P) (g P)) :=
  d.add v w

theorem smul (v : d.Has x f) (c : ZMod q) : d.Has (c • x) f := d.smul v c

theorem neg (v : d.Has x f) : d.Has (-x) f := by simpa using v.smul (-1)

theorem sub (v : d.Has x f) (w : d.Has y g) : d.Has (x - y) (fun P ↦ min (f P) (g P)) := by
  simpa only [sub_eq_add_neg] using v.add w.neg

theorem sub_same (v : d.Has x f) (w : d.Has y f) : d.Has (x - y) f := by
  simpa only [min_self] using v.sub w

theorem mul (v : d.Has x f) (w : d.Has y g)
    (b : ∀ U V, h (U + V) ≤ f U + g V) : d.Has (x * y) h := d.mul v w b

end Has

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Reach
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximate reach in Bose worlds

Starting point for the realization of radial probe depth.

We want to reason with arbitrary bounds `f` on depth without requiring
them piecewise linear, nonnegative, or even continuous. At realization
time we want an actual read at the positive part of such a bound, to
within some epsilon. The PL witness itself will not be fixed in advance,
so we phrase this locally, for a single Bose world.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {R E I J : Type} [CommRing R]

/-- The bound `f`, and also 0, can be reached to within `ε` in `W`.
The zero signal is automatically readable at all PL targets, so in this
case we don't require even a PL profile high enough. -/
def Reach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  x = 0 ∨ ∃ v : PL, W.Read x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

/-! ## Multiplication within a world

For this, we require actual taps as opposed to mere reads. We'll use
masks to decompose general reachable signals into such terms.
-/

/-- Reach via taps rather than just reads. -/
def TapReach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  ∃ v : PL, W.Tapped x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Future
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free extensions of Bose worlds

A future extension of a Bose world adds masks at zero cost (path budget).
We work over all Bose systems as worlds; the connection to cost will
only be needed at the end, for finite-row worlds. To realize splits
and products of reaches we may need to pass to such extensions.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}

/-- `V` is a zero-budget path extension of `W` via `e`. -/
abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Forced
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Forced bounds

Depth semantics on genuine signals. This is what we'll use for cost.

Before building the full depth algebra, we also show that any finitely
many forced bounds can be split, starting in any sufficiently precise world.
The algebra-valued semantics will use indeterminates for all possible
such splits.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {q : ℕ} {E I J : Type}

/-- World based on (the centered) `T` and equipped with reach for
all requests in `X`, to within `ε`. -/
structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε

/-- The bound `f` is forced on the signal `x`: whenever all the probes
are realized to a sufficiently good precision, we can pass to a future
extension reaching `f` to a given precision. -/
def Forced (T : View Plane E) (X : Batch q E) (x : E → ZMod q) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0,
    ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.C x) f δ

variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}

/-- A task of splitting a genuine signal on the strength of a
forced bound, with additional penalties `left`, `right`. -/
structure Slot (T : View Plane E) (X : Batch q E) where
  x : E → ZMod q
  f : Plane → ℝ
  forced : Forced T X x f
  left : PL
  right : PL
  disj : ∀ P, min (left P) (right P) ≤ 0

/-- A slot filled: `y` is a valid left half of a split of `s.x`. -/
def Slot.Filled (s : Slot T X) (W : Bose (ZMod q) E I)
    (y : Signal (ZMod q) E I) (ε : ℝ) : Prop :=
  Reach W y (fun P ↦ s.f P + s.left P) ε ∧
    Reach W (Signal.C s.x - y) (fun P ↦ s.f P + s.right P) ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Tariff
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe costs and depth

Internal axiomatic interface for Theorem `t:prules` (1), (2).
We include the convexity bound for probing a vector at varying common
scales in addition to a fixed probe list. This suffices here.

See `API` for the full interface including `t:prules` (3), (4).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type}

/-- Costs of probe requests and resulting state of knowledge.
This interface specifies the rules for this calculus, but not yet
its relation to finite reads and actual tensor prices. -/
structure Tariff (q : ℕ) (T : View Plane E) where
  /-- State of knowledge after a batch of probes. -/
  depth : Batch q E → Depth q E
  request {X : Batch q E} {x} {f : PL} : (x, f) ∈ X → (depth X).Has ((depth X).ι x) f
  holds (X) {V x} : T.center.Holds V x →
    (depth X).Has ((depth X).ι x) (fun P ↦ ⟪V, P⟫)
  /-- On extending a batch, knowledge of genuine signals persists. (The
  extended algebras themselves need not be mapped into one another.) -/
  persist {X Y x g} (h : X ⊆ Y) :
    (depth X).Has ((depth X).ι x) g → (depth Y).Has ((depth Y).ι x) g
  /-- Normalized cost of probing this batch (undefined/default outside
  `Good`, i.e., finite batches of valid probes). -/
  cost : Batch q E → ℝ
  empty : cost ∅ = 0
  mono {X Y} : Good Y → X ⊆ Y → cost X ≤ cost Y
  /-- Depth obviates payment for that portion of a new probe. -/
  inc {X x f} {g : Plane → ℝ} : Good X → IsProbe f →
    Measurable g → (∀ P, 0 ≤ g P) →
    (depth X).Has ((depth X).ι x) g →
    cost (insert (x, f) X) ≤ cost X + ∫ P, max (f P - g P) 0 ∂radial
  convex {X f} (hX : Good X) (hf : IsProbe f) {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Implementation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask implementations of probe lists

Costs defined using increments in dummy-normalized pressure.

We take the supremum over all scales and implementations. Our notion
of implementation does not have to cover every request (cost is
controlled by the case where it does). Requests can also be repeated.
The mask profile must fall uniformly short of its target; the margin
can be arbitrarily small. This is easy to ensure and useful in
establishing exact bounds despite the errors in realizing depth.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E α : Type}

def Implements (X : Batch q E) (m : α → Mask) (x : α → E → ZMod q) : Prop :=
  ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∃ δ > 0, ∀ P, (m i).profile P ≤ f P - δ

variable {X : Batch q E} {m : α → Mask} {x : α → E → ZMod q}

variable [Fact q.Prime] [Finite E]

/-- Rates achieved by individual implementations. -/
def rates (J : ColdPrice (ZMod q)) (T : View Plane E) (X : Batch q E) : Set ℝ :=
  {v | ∃ t > 0, ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ x : α → E → ZMod q,
    Implements X m x ∧ v = J.pricing.maskPrice t T m x - J.center T}

variable {J : ColdPrice (ZMod q)} {T : View Plane E}

/-- The tariff realizes the supremum-of-rates formula for costs. -/
def Tariff.Realizes (D : Tariff q T) (J : ColdPrice (ZMod q)) : Prop :=
  ∀ X, Good X → IsLUB (rates J T X) (D.cost X)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Model
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A model for probe depth

The main lemma `exists_depth` constructs a depth algebra for forced
bounds, i.e., whose depth claims on genuine signals are exactly
`Forced`.

We need an algebra containing all necessary splits. To do this we
take all split requests `Slot` as indeterminates at once. We force as
before but now with annotated worlds providing a substitution for
these indeterminates. To force a depth claim, for each desired output
precision we can select some finite set of splits and assume that the
substitution correctly implements these splits to some input precision.
This is conservative by the filling lemma.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E I J : Type} {T : View Plane E} {X : Batch q E}

namespace Model

abbrev Poly (T : View Plane E) (X : Batch q E) :=
  MvPolynomial (Slot T X) (E → ZMod q)

abbrev Eval (T : View Plane E) (X : Batch q E) (I : Type) :=
  Poly T X →ₐ[ZMod q] Signal (ZMod q) E I

/-! ## Worlds with evaluation -/

/-- World and evaluation are valid with respect to some finite
constraints, up to ε. -/
structure Valid (W : Bose (ZMod q) E I) (φ : Eval T X I)
    (σ : Finset (Slot T X)) (ε : ℝ) : Prop where
  based : Based T X W ε
  constant (x) : φ (MvPolynomial.C x) = Signal.C x
  fill (s) : s ∈ σ → s.Filled W (φ (MvPolynomial.X s)) ε

variable {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {φ : Eval T X I} {σ τ : Finset (Slot T X)} {ε δ : ℝ}

/-! ## Forcing -/

abbrev Claim (T : View Plane E) (X : Batch q E) :=
  {I : Type} → Bose (ZMod q) E I → Eval T X I → Prop

/-- A claim can always be realized in some future provided enough
constraints and accuracy. -/
def Can (P : Claim T X) : Prop :=
  ∃ σ, ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I) (φ : Eval T X I),
    Valid W φ σ ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ P V ((Signal.rename e).comp φ)

variable {P Q : Claim T X}

variable {p r : Poly T X} {f g k : Plane → ℝ}

/-- Starred forcing on the full polynomial algebra. -/
def Deep (p : Poly T X) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, Can (fun W φ ↦ Reach W (φ p) f δ)

/-! ## Depth rules -/

end Model

open Model

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Bins
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope bins for filtered powering

Bin geometry and gate retention rule, following "A filtered power of one
signal", in particular Definition t:retention.

`Bin.sector` uses **open** sectors to describe the regions of potentially
small wall support. A regular bin also carries its **closed** slope interval
`Bin.I` for testing the horizontal fraction.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Geometric slope of a momentum with nonzero horizontal coordinate. -/
def slope (P : Plane) : ℝ := P 1 / P 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-- Sites of K₀. -/
def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}

/-- Extra input site (also in Kcom). -/
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]

/-- Input sites. -/
def Kinsites : Finset Plane := insert p.lowerSite p.K0sites

/-- Input holding cell. -/
def Kin : Cell := Cell.hull p.Kinsites

/-- Common sites. -/
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}

/-- Common holding cell, available for every pulse node. -/
def Kcom : Cell := Cell.hull p.common

/-- Tip for the up packet in a gap split. -/
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]

/-- Tip for the down packet in a gap split. -/
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]

/-- Holding cell for the up packet. -/
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip

/-- Holding cell for the down packet. -/
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip

/-- The controller sites include four corners. For convenience, retain
some additional sites as well (all in the closed lower half-plane). -/
def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}

/-- Controller holding cell. -/
def S : Cell := Cell.hull p.Ssites

/-! ### Elementary inclusions -/

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Circuit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pulse certificates

An exact account of one finished vector computation. Records signal
values, holdings and exact identities *after* all extensions to realize
integer splits. No size, price or asymptotics here.

Paper: "The circuit" in "A filtered power of one signal". We describe
it for signals with values in any commutative ring; in particular:

* 𝓞 K × 𝓞 K: run full-value and leading-coefficient computations
  in parallel, rather than computing all coefficients (the difference
  tracks lower coefficients);
* ZMod q: for saturation, just leading signals reduced.

`Fork` is the multiplication stage up through (t:rawsum), whose two
branches split input factors and products by angular sectors. We split
even products for rejected pairs (not required, same bounds). `Run`
iterates such stages, gap-splitting and taking the up component.
`Pulse` ends without splitting after the last multiplication. This is
the interface supplied by the integer construction; the final `Fork`
is separately available to pass geometric data to the high seed.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}

/-- Lane vector held on the specified cell. -/
def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holdings of pulse vectors
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pulse construction, statement

For any initial labels and view with the specified access to
controller and inputs, we can realize the abstract pulse circuit
on an extension with bounded birth error. The **final fork** is
particularly important: we bound the sizes of the packets being
multiplied there, as well as of the output.

Here lead and full values are run together, in the product ring.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField

/-- A vector of paired signals has both components within log width `h`. -/
def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def ec5220_1133_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) ec5220_1133_1_26

@[reducible] noncomputable def ec5220_1133_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_19

@[reducible] noncomputable def ec5220_1133_1_41 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)

@[reducible] noncomputable def ec5220_1133_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) ec5220_1133_1_0

@[reducible] noncomputable def ec5220_1133_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_2 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec5220_1133_1_2

@[reducible] noncomputable def ec5220_1133_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) ec5220_1133_1_16

@[reducible] noncomputable def ec5220_1133_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_13

@[reducible] noncomputable def ec5220_1133_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec5220_1133_1_6

@[reducible] noncomputable def ec5220_1133_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec5220_1133_1_18

@[reducible] noncomputable def ec5220_1133_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) ec5220_1133_1_25

@[reducible] noncomputable def ec5220_1133_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_2

@[reducible] noncomputable def ec5220_1133_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) ec5220_1133_1_29

@[reducible] noncomputable def ec5220_1133_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_30

@[reducible] noncomputable def ec5220_1133_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec5220_1133_1_4

@[reducible] noncomputable def ec5220_1133_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_1

@[reducible] noncomputable def ec5220_1133_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_10

@[reducible] noncomputable def ec5220_1133_1_60 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec5220_1133_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec5220_1133_1_11

@[reducible] noncomputable def ec5220_1133_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec5220_1133_1_8

@[reducible] noncomputable def ec5220_1133_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) ec5220_1133_1_12

@[reducible] noncomputable def ec5220_1133_1_65 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) ec5220_1133_1_30

@[reducible] noncomputable def ec5220_1133_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) ec5220_1133_1_27

@[reducible] noncomputable def ec5220_1133_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) ec5220_1133_1_17

@[reducible] noncomputable def ec5220_1133_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_8

@[reducible] noncomputable def ec5220_1133_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec5220_1133_1_47

@[reducible] noncomputable def ec5220_1133_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) ec5220_1133_1_67

@[reducible] noncomputable def ec5220_1133_1_90 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) ec5220_1133_1_54

@[reducible] noncomputable def ec5220_1133_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_46

@[reducible] noncomputable def ec5220_1133_1_92 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec5220_1133_1_41 q p)

@[reducible] noncomputable def ec5220_1133_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_52

@[reducible] noncomputable def ec5220_1133_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec5220_1133_1_62

@[reducible] noncomputable def ec5220_1133_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_40

@[reducible] noncomputable def ec5220_1133_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) ec5220_1133_1_64

@[reducible] noncomputable def ec5220_1133_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) ec5220_1133_1_45

@[reducible] noncomputable def ec5220_1133_1_103 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) (ec5220_1133_1_41 q p)

@[reducible] noncomputable def ec5220_1133_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_51

@[reducible] noncomputable def ec5220_1133_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_57

@[reducible] noncomputable def ec5220_1133_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_54

@[reducible] noncomputable def ec5220_1133_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_59

@[reducible] noncomputable def ec5220_1133_1_109 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec5220_1133_1_41 q p)

@[reducible] noncomputable def ec5220_1133_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) ec5220_1133_1_38

@[reducible] noncomputable def ec5220_1133_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_114 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1133_1_41 q p)

@[reducible] noncomputable def ec5220_1133_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec5220_1133_1_56

@[reducible] noncomputable def ec5220_1133_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) ec5220_1133_1_49

@[reducible] noncomputable def ec5220_1133_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) ec5220_1133_1_53

@[reducible] noncomputable def ec5220_1133_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105

@[reducible] noncomputable def ec5220_1133_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_108

@[reducible] noncomputable def ec5220_1133_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_91

@[reducible] noncomputable def ec5220_1133_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_106

@[reducible] noncomputable def ec5220_1133_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113

@[reducible] noncomputable def ec5220_1133_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107

@[reducible] noncomputable def ec5220_1133_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_98

@[reducible] noncomputable def ec5220_1133_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308))

@[reducible] noncomputable def ec5220_1133_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec5220_1133_1_15 ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec5220_1133_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec5220_1133_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596))

@[reducible] noncomputable def ec5220_1133_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec5220_1133_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec5220_1133_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404))

@[reducible] noncomputable def ec5220_1133_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688))

@[reducible] noncomputable def ec5220_1133_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184))

@[reducible] noncomputable def ec5220_1133_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400))

@[reducible] noncomputable def ec5220_1133_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec5220_1133_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936))

@[reducible] noncomputable def ec5220_1133_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec5220_1133_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768))

@[reducible] noncomputable def ec5220_1133_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396))

@[reducible] noncomputable def ec5220_1133_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128))

@[reducible] noncomputable def ec5220_1133_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288))

@[reducible] noncomputable def ec5220_1133_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_177

@[reducible] noncomputable def ec5220_1133_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072))

@[reducible] noncomputable def ec5220_1133_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628))

@[reducible] noncomputable def ec5220_1133_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_290

@[reducible] noncomputable def ec5220_1133_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_315

@[reducible] noncomputable def ec5220_1133_1_377 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_301 (ec5220_1133_1_14 q p)

@[reducible] noncomputable def ec5220_1133_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_363

@[reducible] noncomputable def ec5220_1133_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_391

@[reducible] noncomputable def ec5220_1133_1_401 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_377 q p ec5220_1133_1_39

@[reducible] noncomputable def ec5220_1133_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec5220_1133_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270

@[reducible] noncomputable def ec5220_1133_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253

@[reducible] noncomputable def ec5220_1133_1_404 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_377 q p ec5220_1133_1_55

@[reducible] noncomputable def ec5220_1133_1_405 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_377 q p ec5220_1133_1_44

@[reducible] noncomputable def ec5220_1133_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_2) :=
  ec5220_1133_1_43 ec5220_1133_1_34 ec5220_1133_1_255

@[reducible] noncomputable def ec5220_1133_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_396

@[reducible] noncomputable def ec5220_1133_1_411 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_399

@[reducible] noncomputable def ec5220_1133_1_412 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_43 (ec5220_1133_1_41 q p) ec5220_1133_1_255

@[reducible] noncomputable def ec5220_1133_1_414 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_401 q p)

@[reducible] noncomputable def ec5220_1133_1_415 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p)

@[reducible] noncomputable def ec5220_1133_1_416 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_404 q p)

@[reducible] noncomputable def ec5220_1133_1_417 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)

@[reducible] noncomputable def ec5220_1133_1_425 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_407

@[reducible] noncomputable def ec5220_1133_1_426 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_415 q p)

@[reducible] noncomputable def ec5220_1133_1_428 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_21 (ec5220_1133_1_405 q p)

@[reducible] noncomputable def ec5220_1133_1_430 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec5220_1133_1_415 q p)

@[reducible] noncomputable def ec5220_1133_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_8) :=
  ec5220_1133_1_63 ec5220_1133_1_135 ec5220_1133_1_236

@[reducible] noncomputable def ec5220_1133_1_432 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec5220_1133_1_416 q p)

@[reducible] noncomputable def ec5220_1133_1_434 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec5220_1133_1_417 q p)

@[reducible] noncomputable def ec5220_1133_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_425

@[reducible] noncomputable def ec5220_1133_1_445 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p)

@[reducible] noncomputable def ec5220_1133_1_449 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_445 q p)

@[reducible] noncomputable def ec5220_1133_1_451 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_21 (ec5220_1133_1_428 q p)

@[reducible] noncomputable def ec5220_1133_1_458 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec5220_1133_1_445 q p)

@[reducible] noncomputable def ec5220_1133_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_442

@[reducible] noncomputable def ec5220_1133_1_473 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)

@[reducible] noncomputable def ec5220_1133_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_470

@[reducible] noncomputable def ec5220_1133_1_492 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec5220_1133_1_473 q p)

@[reducible] noncomputable def ec5220_1133_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_478

@[reducible] noncomputable def ec5220_1133_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

@[reducible] noncomputable def ec5220_1133_1_500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec5220_1133_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402

@[reducible] noncomputable def ec5220_1133_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403

@[reducible] noncomputable def ec5220_1133_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_493

@[reducible] noncomputable def ec5220_1133_1_507 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_110 (ec5220_1133_1_451 q p)

@[reducible] noncomputable def ec5220_1133_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_506

@[reducible] noncomputable def ec5220_1133_1_515 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) ec5220_1133_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274

@[reducible] noncomputable def ec5220_1133_1_517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec5220_1133_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239

@[reducible] noncomputable def ec5220_1133_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_514

@[reducible] noncomputable def ec5220_1133_1_520 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516

@[reducible] noncomputable def ec5220_1133_1_521 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) ec5220_1133_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286

@[reducible] noncomputable def ec5220_1133_1_523 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) ec5220_1133_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250

@[reducible] noncomputable def ec5220_1133_1_525 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec5220_1133_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276

@[reducible] noncomputable def ec5220_1133_1_527 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_507 q p ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_536 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

@[reducible] noncomputable def ec5220_1133_1_542 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_65 (ec5220_1133_1_445 q p) ec5220_1133_1_295

@[reducible] noncomputable def ec5220_1133_1_550 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_65 (ec5220_1133_1_473 q p) ec5220_1133_1_295

@[reducible] noncomputable def ec5220_1133_1_551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec5220_1133_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501

@[reducible] noncomputable def ec5220_1133_1_552 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293

@[reducible] noncomputable def ec5220_1133_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec5220_1133_1_51 ec5220_1133_1_520

@[reducible] noncomputable def ec5220_1133_1_559 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_110 ec5220_1133_1_399 (ec5220_1133_1_401 q p)

@[reducible] noncomputable def ec5220_1133_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec5220_1133_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517

@[reducible] noncomputable def ec5220_1133_1_567 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)

@[reducible] noncomputable def ec5220_1133_1_571 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) ec5220_1133_1_67) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p)

@[reducible] noncomputable def ec5220_1133_1_574 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec5220_1133_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p)

@[reducible] noncomputable def ec5220_1133_1_575 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) ec5220_1133_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p)

@[reducible] noncomputable def ec5220_1133_1_579 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_23 (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec5220_1133_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec5220_1133_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275

@[reducible] noncomputable def ec5220_1133_1_582 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_507 q p (ec5220_1133_1_401 q p)

@[reducible] noncomputable def ec5220_1133_1_585 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_110 (ec5220_1133_1_559 q p)

@[reducible] noncomputable def ec5220_1133_1_591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

@[reducible] noncomputable def ec5220_1133_1_593 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_582 q p)

@[reducible] noncomputable def ec5220_1133_1_594 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_582 q p)

@[reducible] noncomputable def ec5220_1133_1_600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

@[reducible] noncomputable def ec5220_1133_1_601 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec5220_1133_1_594 q p)

@[reducible] noncomputable def ec5220_1133_1_617 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

@[reducible] noncomputable def ec5220_1133_1_618 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

@[reducible] noncomputable def ec5220_1133_1_621 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_585 q p ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_624 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

@[reducible] noncomputable def ec5220_1133_1_625 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

@[reducible] noncomputable def ec5220_1133_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_51) :=
  ec5220_1133_1_554 ec5220_1133_1_406

@[reducible] noncomputable def ec5220_1133_1_656 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) ec5220_1133_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p)

@[reducible] noncomputable def ec5220_1133_1_657 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec5220_1133_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_554 (ec5220_1133_1_412 q p)

@[reducible] noncomputable def ec5220_1133_1_660 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) ec5220_1133_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257

@[reducible] noncomputable def ec5220_1133_1_661 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) ec5220_1133_1_12) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266

@[reducible] noncomputable def ec5220_1133_1_664 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_90 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p)

@[reducible] noncomputable def ec5220_1133_1_670 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p)

@[reducible] noncomputable def ec5220_1133_1_679 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

@[reducible] noncomputable def ec5220_1133_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec5220_1133_1_173 ec5220_1133_1_653

@[reducible] noncomputable def ec5220_1133_1_685 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_173 (ec5220_1133_1_657 q p)

@[reducible] noncomputable def ec5220_1133_1_694 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_60 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p)

@[reducible] noncomputable def ec5220_1133_1_697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec5220_1133_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_90 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p)

@[reducible] noncomputable def ec5220_1133_1_700 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec5220_1133_1_559 q p) (ec5220_1133_1_428 q p)

@[reducible] noncomputable def ec5220_1133_1_701 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_201 (ec5220_1133_1_664 q p)

@[reducible] noncomputable def ec5220_1133_1_706 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_585 q p (ec5220_1133_1_451 q p)

@[reducible] noncomputable def ec5220_1133_1_709 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_706 q p)

@[reducible] noncomputable def ec5220_1133_1_712 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

@[reducible] noncomputable def ec5220_1133_1_719 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_201 (ec5220_1133_1_697 q p)

@[reducible] noncomputable def ec5220_1133_1_727 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Max.max Real Real.instMax (ec5220_1133_1_700 q p) ec5220_1133_1_80

@[reducible] noncomputable def ec5220_1133_1_728 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p)

@[reducible] noncomputable def ec5220_1133_1_730 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_727 q p)

@[reducible] noncomputable def ec5220_1133_1_732 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_22 (ec5220_1133_1_728 q p)

@[reducible] noncomputable def ec5220_1133_1_734 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_585 q p (ec5220_1133_1_527 q p)

@[reducible] noncomputable def ec5220_1133_1_735 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_732 q p)

@[reducible] noncomputable def ec5220_1133_1_741 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_732 q p) ec5220_1133_1_135

@[reducible] noncomputable def ec5220_1133_1_742 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_22 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec5220_1133_1_728 q p) ec5220_1133_1_50)

@[reducible] noncomputable def ec5220_1133_1_743 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) ec5220_1133_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277

@[reducible] noncomputable def ec5220_1133_1_744 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_63 (ec5220_1133_1_727 q p) ec5220_1133_1_236

@[reducible] noncomputable def ec5220_1133_1_745 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_742 q p)

@[reducible] noncomputable def ec5220_1133_1_747 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) ec5220_1133_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267

@[reducible] noncomputable def ec5220_1133_1_748 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) ec5220_1133_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) ec5220_1133_1_0 (ec5220_1133_1_732 q p) ec5220_1133_1_288

@[reducible] noncomputable def ec5220_1133_1_749 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_23 (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec5220_1133_1_750 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_15 (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec5220_1133_1_754 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

@[reducible] noncomputable def ec5220_1133_1_763 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

@[reducible] noncomputable def ec5220_1133_1_772 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_19) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) ec5220_1133_1_19 (ec5220_1133_1_742 q p) ec5220_1133_1_232

@[reducible] noncomputable def ec5220_1133_1_773 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258

@[reducible] noncomputable def ec5220_1133_1_774 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) ec5220_1133_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p)

@[reducible] noncomputable def ec5220_1133_1_788 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

@[reducible] noncomputable def ec5220_1133_1_791 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) ec5220_1133_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p)

@[reducible] noncomputable def ec5220_1133_1_799 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) ec5220_1133_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p)

@[reducible] noncomputable def ec5220_1133_1_804 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

@[reducible] noncomputable def ec5220_1133_1_811 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

@[reducible] noncomputable def ec5220_1133_1_812 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p)

@[reducible] noncomputable def ec5220_1133_1_823 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) ec5220_1133_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p)

@[reducible] noncomputable def ec5220_1133_1_829 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

@[reducible] noncomputable def ec5220_1133_1_844 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_96 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p)

@[reducible] noncomputable def ec5220_1133_1_847 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_63 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p)

@[reducible] noncomputable def ec5220_1133_1_848 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_60 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p)

@[reducible] noncomputable def ec5220_1133_1_849 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_199 (ec5220_1133_1_844 q p)

@[reducible] noncomputable def ec5220_1133_1_857 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) ec5220_1133_1_40 (ec5220_1133_1_732 q p) (ec5220_1133_1_772 q p)

@[reducible] noncomputable def ec5220_1133_1_858 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec5220_1133_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p)

@[reducible] noncomputable def ec5220_1133_1_859 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec5220_1133_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_96 ec5220_1133_1_135 (ec5220_1133_1_847 q p)

@[reducible] noncomputable def ec5220_1133_1_865 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

@[reducible] noncomputable def ec5220_1133_1_867 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_199 (ec5220_1133_1_859 q p)

@[reducible] noncomputable def ec5220_1133_1_873 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_857 q p)

@[reducible] noncomputable def ec5220_1133_1_879 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

@[reducible] noncomputable def ec5220_1133_1_886 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p)

@[reducible] noncomputable def ec5220_1133_1_903 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p)

@[reducible] noncomputable def ec5220_1133_1_905 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p)

@[reducible] noncomputable def ec5220_1133_1_910 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p)

@[reducible] noncomputable def ec5220_1133_1_915 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p)

@[reducible] noncomputable def ec5220_1133_1_919 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p)

@[reducible] noncomputable def ec5220_1133_1_920 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p)

@[reducible] noncomputable def ec5220_1133_1_922 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p)

@[reducible] noncomputable def ec5220_1133_1_927 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p)

@[reducible] noncomputable def ec5220_1133_1_932 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p)

@[reducible] noncomputable def ec5220_1133_1_937 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p)

@[reducible] noncomputable def ec5220_1133_1_939 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_478) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p)

@[reducible] noncomputable def ec5220_1133_1_941 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p)

@[reducible] noncomputable def ec5220_1133_1_942 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_506) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p)

@[reducible] noncomputable def ec5220_1133_1_945 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) ec5220_1133_1_514) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p)

@[reducible] noncomputable def ec5220_1133_1_951 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

@[reducible] noncomputable def ec5220_1133_1_1204 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_19) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_772 q p

@[reducible] noncomputable def ec5220_1133_1_1205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) ec5220_1133_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_857 q p

@[reducible] noncomputable def ec5220_1133_1_1208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_742 q p

@[reducible] noncomputable def ec5220_1133_1_1212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_763 q p

@[reducible] noncomputable def ec5220_1133_1_1221 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_732 q p

@[reducible] noncomputable def ec5220_1133_1_1223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_404 q p

@[reducible] noncomputable def ec5220_1133_1_1224 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_879 q p

@[reducible] noncomputable def ec5220_1183_1_2 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec5220_1183_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec5220_1183_1_4

@[reducible] noncomputable def ec5220_1183_1_17 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_2 q p)

@[reducible] noncomputable def ec5220_1183_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_5

@[reducible] noncomputable def ec5220_1183_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_18

@[reducible] noncomputable def ec5220_1183_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_24

@[reducible] noncomputable def ec5220_1183_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_28

@[reducible] noncomputable def ec5220_1183_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec5220_1183_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec5220_1183_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_30

@[reducible] noncomputable def ec5220_1183_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_34

@[reducible] noncomputable def ec5220_1183_1_37 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_33 (ec5220_1183_1_2 q p)

@[reducible] noncomputable def ec5220_1183_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_36

@[reducible] noncomputable def ec5220_1183_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_38

@[reducible] noncomputable def ec5220_1183_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_37 q p ec5220_1183_1_13

@[reducible] noncomputable def ec5220_1183_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_37 q p ec5220_1183_1_15

@[reducible] noncomputable def ec5220_1183_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec5220_1183_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_39

@[reducible] noncomputable def ec5220_1183_1_46 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_43 q p)

@[reducible] noncomputable def ec5220_1183_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_42 q p)

@[reducible] noncomputable def ec5220_1183_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_0 (ec5220_1183_1_42 q p)

@[reducible] noncomputable def ec5220_1183_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_45

@[reducible] noncomputable def ec5220_1183_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_0 (ec5220_1183_1_43 q p)

@[reducible] noncomputable def ec5220_1183_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_50

@[reducible] noncomputable def ec5220_1183_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_49 q p)

@[reducible] noncomputable def ec5220_1183_1_54 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_51 q p)

@[reducible] noncomputable def ec5220_1183_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) (nat_lit 1) (ec5220_1183_1_47 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 272912))

@[reducible] noncomputable def ec5220_1183_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1183_1_73

@[reducible] noncomputable def ec5220_1183_1_78 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_5 ec5220_1183_1_22 (ec5220_1183_1_58 q p)

@[reducible] noncomputable def ec5220_1183_1_94 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_18 (ec5220_1183_1_17 q p) (ec5220_1183_1_78 q p)

@[reducible] noncomputable def ec5220_1183_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec5220_1183_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec5220_1183_1_4 ec5220_1183_1_73 ec5220_1183_1_31

@[reducible] noncomputable def ec5220_1183_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95

@[reducible] noncomputable def ec5220_1183_1_122 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_24 ec5220_1183_1_77 (ec5220_1183_1_94 q p)

@[reducible] noncomputable def ec5220_1183_1_127 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_28 ec5220_1183_1_44 (ec5220_1183_1_122 q p)

@[reducible] noncomputable def ec5220_1183_1_128 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_30 ec5220_1183_1_10 (ec5220_1183_1_127 q p)

@[reducible] noncomputable def ec5220_1183_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_34 ec5220_1183_1_9 (ec5220_1183_1_128 q p)

@[reducible] noncomputable def ec5220_1183_1_134 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_36 ec5220_1183_1_8 (ec5220_1183_1_130 q p)

@[reducible] noncomputable def ec5220_1183_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_38 ec5220_1183_1_11 (ec5220_1183_1_134 q p)

@[reducible] noncomputable def ec5220_1183_1_138 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_39 (ec5220_1183_1_54 q p) (ec5220_1183_1_137 q p)

@[reducible] noncomputable def ec5220_1183_1_141 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_45 (ec5220_1183_1_46 q p) (ec5220_1183_1_138 q p)

@[reducible] noncomputable def ec5220_1183_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) ec5220_1183_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) ec5220_1183_1_50 (ec5220_1183_1_53 q p) (ec5220_1183_1_141 q p)

@[reducible] noncomputable def ec5220_1183_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)

@[reducible] noncomputable def ec5220_1183_1_203 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_51 q p

@[reducible] noncomputable def ec5220_1183_1_204 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_49 q p

@[reducible] noncomputable def ec5220_1183_1_206 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_53 q p

@[reducible] noncomputable def ec5220_1183_1_207 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_54 q p

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

theorem reg_iff : i.reg ↔ ∃ j, i = Fan.Bin.mid j := by
  cases i <;> simp [reg]
  exact ⟨_, rfl⟩

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f

/-! ### One branch -/

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

end Build

open Build Birth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

@[reducible] noncomputable def ec9403_2955_1_1 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec9403_2955_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_9

@[reducible] noncomputable def ec9403_2955_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_2

@[reducible] noncomputable def ec9403_2955_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_2955_1_6

@[reducible] noncomputable def ec9403_2955_1_23 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_1 q p)

@[reducible] noncomputable def ec9403_2955_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_17

@[reducible] noncomputable def ec9403_2955_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_16

@[reducible] noncomputable def ec9403_2955_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_28

@[reducible] noncomputable def ec9403_2955_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_33

@[reducible] noncomputable def ec9403_2955_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) (nat_lit 1) ec9403_2955_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 215344))

@[reducible] noncomputable def ec9403_2955_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_34

@[reducible] noncomputable def ec9403_2955_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec9403_2955_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec9403_2955_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_38

@[reducible] noncomputable def ec9403_2955_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_42

@[reducible] noncomputable def ec9403_2955_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_47

@[reducible] noncomputable def ec9403_2955_1_55 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_46 (ec9403_2955_1_1 q p)

@[reducible] noncomputable def ec9403_2955_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_53

@[reducible] noncomputable def ec9403_2955_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_57

@[reducible] noncomputable def ec9403_2955_1_66 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_55 q p ec9403_2955_1_15

@[reducible] noncomputable def ec9403_2955_1_67 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_55 q p ec9403_2955_1_20

@[reducible] noncomputable def ec9403_2955_1_68 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_55 q p ec9403_2955_1_18

@[reducible] noncomputable def ec9403_2955_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_2955_1_61

@[reducible] noncomputable def ec9403_2955_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_60

@[reducible] noncomputable def ec9403_2955_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_67 q p)

@[reducible] noncomputable def ec9403_2955_1_77 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_68 q p)

@[reducible] noncomputable def ec9403_2955_1_78 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_66 q p)

@[reducible] noncomputable def ec9403_2955_1_81 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_0 (ec9403_2955_1_66 q p)

@[reducible] noncomputable def ec9403_2955_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_72

@[reducible] noncomputable def ec9403_2955_1_84 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_0 (ec9403_2955_1_68 q p)

@[reducible] noncomputable def ec9403_2955_1_85 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_0 (ec9403_2955_1_67 q p)

@[reducible] noncomputable def ec9403_2955_1_86 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_81 q p)

@[reducible] noncomputable def ec9403_2955_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_83

@[reducible] noncomputable def ec9403_2955_1_89 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_84 q p)

@[reducible] noncomputable def ec9403_2955_1_90 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_85 q p)

@[reducible] noncomputable def ec9403_2955_1_91 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_0 (ec9403_2955_1_81 q p)

@[reducible] noncomputable def ec9403_2955_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_88

@[reducible] noncomputable def ec9403_2955_1_97 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_91 q p)

@[reducible] noncomputable def ec9403_2955_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_93

@[reducible] noncomputable def ec9403_2955_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_99

@[reducible] noncomputable def ec9403_2955_1_101 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_31 (ec9403_2955_1_91 q p)

@[reducible] noncomputable def ec9403_2955_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_100

@[reducible] noncomputable def ec9403_2955_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_9 ec9403_2955_1_69 ec9403_2955_1_39

@[reducible] noncomputable def ec9403_2955_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_2955_1_110

@[reducible] noncomputable def ec9403_2955_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_101 q p ec9403_2955_1_24

@[reducible] noncomputable def ec9403_2955_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_2955_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec9403_2955_1_6 ec9403_2955_1_110 ec9403_2955_1_41

@[reducible] noncomputable def ec9403_2955_1_142 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_30 (ec9403_2955_1_85 q p) (ec9403_2955_1_85 q p)

@[reducible] noncomputable def ec9403_2955_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_101 q p (ec9403_2955_1_85 q p)

@[reducible] noncomputable def ec9403_2955_1_154 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_2955_1_150 q p)

@[reducible] noncomputable def ec9403_2955_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9403_2955_1_21 ec9403_2955_1_141

@[reducible] noncomputable def ec9403_2955_1_165 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) (nat_lit 1) (ec9403_2955_1_150 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192))

@[reducible] noncomputable def ec9403_2955_1_176 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_31 ec9403_2955_1_61 (ec9403_2955_1_142 q p)

@[reducible] noncomputable def ec9403_2955_1_179 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_101 q p (ec9403_2955_1_142 q p)

@[reducible] noncomputable def ec9403_2955_1_181 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_2955_1_179 q p)

@[reducible] noncomputable def ec9403_2955_1_182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec9403_2955_1_2 (ec9403_2955_1_84 q p) (ec9403_2955_1_165 q p)

@[reducible] noncomputable def ec9403_2955_1_192 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_16 (ec9403_2955_1_154 q p) ec9403_2955_1_114

@[reducible] noncomputable def ec9403_2955_1_197 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_101 q p (ec9403_2955_1_176 q p)

@[reducible] noncomputable def ec9403_2955_1_199 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_2955_1_150 q p) (ec9403_2955_1_150 q p)

@[reducible] noncomputable def ec9403_2955_1_201 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_33 ec9403_2955_1_13 (ec9403_2955_1_192 q p)

@[reducible] noncomputable def ec9403_2955_1_216 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_30 (ec9403_2955_1_142 q p) (ec9403_2955_1_176 q p)

@[reducible] noncomputable def ec9403_2955_1_219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_31 (ec9403_2955_1_216 q p)

@[reducible] noncomputable def ec9403_2955_1_221 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_219 q p ec9403_2955_1_24

@[reducible] noncomputable def ec9403_2955_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_38 ec9403_2955_1_115 (ec9403_2955_1_201 q p)

@[reducible] noncomputable def ec9403_2955_1_227 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_219 q p (ec9403_2955_1_91 q p)

@[reducible] noncomputable def ec9403_2955_1_230 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real (@GroupWithZero.toDivInvMonoid Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))) (ec9403_2955_1_216 q p) (ec9403_2955_1_81 q p)

@[reducible] noncomputable def ec9403_2955_1_231 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_219 q p (ec9403_2955_1_119 q p)

@[reducible] noncomputable def ec9403_2955_1_232 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_2955_1_179 q p) (ec9403_2955_1_197 q p)

@[reducible] noncomputable def ec9403_2955_1_233 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_42 (ec9403_2955_1_89 q p) (ec9403_2955_1_225 q p)

@[reducible] noncomputable def ec9403_2955_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_47 ec9403_2955_1_12 (ec9403_2955_1_233 q p)

@[reducible] noncomputable def ec9403_2955_1_239 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_53 (ec9403_2955_1_77 q p) (ec9403_2955_1_234 q p)

@[reducible] noncomputable def ec9403_2955_1_240 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec9403_2955_1_17 (ec9403_2955_1_227 q p) (ec9403_2955_1_182 q p)

@[reducible] noncomputable def ec9403_2955_1_241 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_57 ec9403_2955_1_11 (ec9403_2955_1_239 q p)

@[reducible] noncomputable def ec9403_2955_1_243 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_60 ec9403_2955_1_10 (ec9403_2955_1_241 q p)

@[reducible] noncomputable def ec9403_2955_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_72 (ec9403_2955_1_97 q p) (ec9403_2955_1_243 q p)

@[reducible] noncomputable def ec9403_2955_1_246 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec9403_2955_1_28 (ec9403_2955_1_179 q p) (ec9403_2955_1_240 q p)

@[reducible] noncomputable def ec9403_2955_1_247 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_83 (ec9403_2955_1_23 q p) (ec9403_2955_1_245 q p)

@[reducible] noncomputable def ec9403_2955_1_250 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_88 (ec9403_2955_1_86 q p) (ec9403_2955_1_247 q p)

@[reducible] noncomputable def ec9403_2955_1_251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec9403_2955_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec9403_2955_1_34 (ec9403_2955_1_197 q p) (ec9403_2955_1_246 q p)

@[reducible] noncomputable def ec9403_2955_1_253 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_93) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_93 (ec9403_2955_1_78 q p) (ec9403_2955_1_250 q p)

@[reducible] noncomputable def ec9403_2955_1_257 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec9403_2955_1_40 (ec9403_2955_1_251 q p)

@[reducible] noncomputable def ec9403_2955_1_263 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_99 (ec9403_2955_1_90 q p) (ec9403_2955_1_253 q p)

@[reducible] noncomputable def ec9403_2955_1_264 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 215344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 215344) ec9403_2955_1_100) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 215344) ec9403_2955_1_100 (ec9403_2955_1_75 q p) (ec9403_2955_1_263 q p)

@[reducible] noncomputable def ec9403_2955_1_269 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 215344) ec9403_2955_1_102 (ec9403_2955_1_264 q p)

@[reducible] noncomputable def ec9403_2955_1_423 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_84 q p

@[reducible] noncomputable def ec9403_2955_1_425 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_91 q p

@[reducible] noncomputable def ec9403_2955_1_428 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_257 q p

@[reducible] noncomputable def ec9403_2955_1_429 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_150 q p

@[reducible] noncomputable def ec9403_2955_1_431 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_2955_1_227 q p

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

@[reducible] noncomputable def ec9403_4037_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_14 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec9403_4037_1_16 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec9403_4037_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_4037_1_21

@[reducible] noncomputable def ec9403_4037_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_3

@[reducible] noncomputable def ec9403_4037_1_35 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)

@[reducible] noncomputable def ec9403_4037_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec9403_4037_1_13

@[reducible] noncomputable def ec9403_4037_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_2

@[reducible] noncomputable def ec9403_4037_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec9403_4037_1_22

@[reducible] noncomputable def ec9403_4037_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_20

@[reducible] noncomputable def ec9403_4037_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_17

@[reducible] noncomputable def ec9403_4037_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec9403_4037_1_5

@[reducible] noncomputable def ec9403_4037_1_46 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec9403_4037_1_4

@[reducible] noncomputable def ec9403_4037_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_4

@[reducible] noncomputable def ec9403_4037_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24

@[reducible] noncomputable def ec9403_4037_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_4037_1_1

@[reducible] noncomputable def ec9403_4037_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_11

@[reducible] noncomputable def ec9403_4037_1_54 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec9403_4037_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec9403_4037_1_24

@[reducible] noncomputable def ec9403_4037_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec9403_4037_1_25

@[reducible] noncomputable def ec9403_4037_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Nat.cast Real Real.instNatCast (ec9403_4037_1_16 q p)

@[reducible] noncomputable def ec9403_4037_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec9403_4037_1_36

@[reducible] noncomputable def ec9403_4037_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_43

@[reducible] noncomputable def ec9403_4037_1_76 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec9403_4037_1_35 q p)

@[reducible] noncomputable def ec9403_4037_1_77 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec9403_4037_1_35 q p)

@[reducible] noncomputable def ec9403_4037_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_4037_1_52

@[reducible] noncomputable def ec9403_4037_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_47

@[reducible] noncomputable def ec9403_4037_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_33

@[reducible] noncomputable def ec9403_4037_1_86 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec9403_4037_1_35 q p)

@[reducible] noncomputable def ec9403_4037_1_87 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec9403_4037_1_35 q p)

@[reducible] noncomputable def ec9403_4037_1_88 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec9403_4037_1_35 q p)

@[reducible] noncomputable def ec9403_4037_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_41

@[reducible] noncomputable def ec9403_4037_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_48

@[reducible] noncomputable def ec9403_4037_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_37

@[reducible] noncomputable def ec9403_4037_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_53

@[reducible] noncomputable def ec9403_4037_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec9403_4037_1_44

@[reducible] noncomputable def ec9403_4037_1_107 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_73 q p)

@[reducible] noncomputable def ec9403_4037_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_4037_1_58

@[reducible] noncomputable def ec9403_4037_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_75

@[reducible] noncomputable def ec9403_4037_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_93

@[reducible] noncomputable def ec9403_4037_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80

@[reducible] noncomputable def ec9403_4037_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_89

@[reducible] noncomputable def ec9403_4037_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec9403_4037_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec9403_4037_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_82

@[reducible] noncomputable def ec9403_4037_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_96

@[reducible] noncomputable def ec9403_4037_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec9403_4037_1_18 ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec9403_4037_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22594224))

@[reducible] noncomputable def ec9403_4037_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec9403_4037_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_135

@[reducible] noncomputable def ec9403_4037_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468))

@[reducible] noncomputable def ec9403_4037_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 114724))

@[reducible] noncomputable def ec9403_4037_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec9403_4037_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec9403_4037_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768))

@[reducible] noncomputable def ec9403_4037_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec9403_4037_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_146

@[reducible] noncomputable def ec9403_4037_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5804752))

@[reducible] noncomputable def ec9403_4037_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_182

@[reducible] noncomputable def ec9403_4037_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_164

@[reducible] noncomputable def ec9403_4037_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_199

@[reducible] noncomputable def ec9403_4037_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_195 (ec9403_4037_1_14 q p)

@[reducible] noncomputable def ec9403_4037_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_224

@[reducible] noncomputable def ec9403_4037_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_245

@[reducible] noncomputable def ec9403_4037_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_233

@[reducible] noncomputable def ec9403_4037_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_252

@[reducible] noncomputable def ec9403_4037_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_257

@[reducible] noncomputable def ec9403_4037_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_3 ec9403_4037_1_29 ec9403_4037_1_183

@[reducible] noncomputable def ec9403_4037_1_271 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_236 q p ec9403_4037_1_40

@[reducible] noncomputable def ec9403_4037_1_272 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_236 q p ec9403_4037_1_39

@[reducible] noncomputable def ec9403_4037_1_273 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_236 q p ec9403_4037_1_50

@[reducible] noncomputable def ec9403_4037_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec9403_4037_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec9403_4037_1_5 ec9403_4037_1_27 ec9403_4037_1_173

@[reducible] noncomputable def ec9403_4037_1_275 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_236 q p ec9403_4037_1_56

@[reducible] noncomputable def ec9403_4037_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_20 ec9403_4037_1_29 ec9403_4037_1_160

@[reducible] noncomputable def ec9403_4037_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_4) :=
  ec9403_4037_1_46 ec9403_4037_1_29 ec9403_4037_1_178

@[reducible] noncomputable def ec9403_4037_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec9403_4037_1_17 ec9403_4037_1_58 ec9403_4037_1_137

@[reducible] noncomputable def ec9403_4037_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_264

@[reducible] noncomputable def ec9403_4037_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_265

@[reducible] noncomputable def ec9403_4037_1_281 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec9403_4037_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) ec9403_4037_1_13 (ec9403_4037_1_35 q p) ec9403_4037_1_177

@[reducible] noncomputable def ec9403_4037_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_4037_1_266

@[reducible] noncomputable def ec9403_4037_1_285 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_46 (ec9403_4037_1_35 q p) ec9403_4037_1_178

@[reducible] noncomputable def ec9403_4037_1_286 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)

@[reducible] noncomputable def ec9403_4037_1_287 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_273 q p)

@[reducible] noncomputable def ec9403_4037_1_288 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_271 q p)

@[reducible] noncomputable def ec9403_4037_1_290 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_272 q p)

@[reducible] noncomputable def ec9403_4037_1_293 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_4037_1_282

@[reducible] noncomputable def ec9403_4037_1_294 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)

@[reducible] noncomputable def ec9403_4037_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_280

@[reducible] noncomputable def ec9403_4037_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_279

@[reducible] noncomputable def ec9403_4037_1_297 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_287 q p)

@[reducible] noncomputable def ec9403_4037_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) ec9403_4037_1_11 ec9403_4037_1_116 ec9403_4037_1_168

@[reducible] noncomputable def ec9403_4037_1_302 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec9403_4037_1_288 q p)

@[reducible] noncomputable def ec9403_4037_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_295

@[reducible] noncomputable def ec9403_4037_1_306 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_294 q p)

@[reducible] noncomputable def ec9403_4037_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_296

@[reducible] noncomputable def ec9403_4037_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_308

@[reducible] noncomputable def ec9403_4037_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_303

@[reducible] noncomputable def ec9403_4037_1_315 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec9403_4037_1_290 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec9403_4037_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_313

@[reducible] noncomputable def ec9403_4037_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_311

@[reducible] noncomputable def ec9403_4037_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec9403_4037_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec9403_4037_1_44 ec9403_4037_1_30 ec9403_4037_1_274

@[reducible] noncomputable def ec9403_4037_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_41 ec9403_4037_1_31 ec9403_4037_1_276

@[reducible] noncomputable def ec9403_4037_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_327

@[reducible] noncomputable def ec9403_4037_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec9403_4037_1_43 ec9403_4037_1_31 ec9403_4037_1_278

@[reducible] noncomputable def ec9403_4037_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_33 ec9403_4037_1_31 ec9403_4037_1_270

@[reducible] noncomputable def ec9403_4037_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_337

@[reducible] noncomputable def ec9403_4037_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24) :=
  ec9403_4037_1_54 ec9403_4037_1_266 ec9403_4037_1_157

@[reducible] noncomputable def ec9403_4037_1_362 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) ec9403_4037_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) ec9403_4037_1_25 (ec9403_4037_1_271 q p) ec9403_4037_1_167

@[reducible] noncomputable def ec9403_4037_1_367 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec9403_4037_1_22) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec9403_4037_1_22 (ec9403_4037_1_35 q p) (ec9403_4037_1_315 q p)

@[reducible] noncomputable def ec9403_4037_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_4037_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec9403_4037_1_1 ec9403_4037_1_282 ec9403_4037_1_171

@[reducible] noncomputable def ec9403_4037_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_4037_1_361

@[reducible] noncomputable def ec9403_4037_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335

@[reducible] noncomputable def ec9403_4037_1_396 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm ec9403_4037_1_192 (Fin ec9403_4037_1_45) ec9403_4037_1_91 ec9403_4037_1_60 fun (i : Fin ec9403_4037_1_45) ↦ Real.norm) X

@[reducible] noncomputable def ec9403_4037_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360

@[reducible] noncomputable def ec9403_4037_1_412 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)

@[reducible] noncomputable def ec9403_4037_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec9403_4037_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec9403_4037_1_75 ec9403_4037_1_27 ec9403_4037_1_339

@[reducible] noncomputable def ec9403_4037_1_418 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)

@[reducible] noncomputable def ec9403_4037_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec9403_4037_1_47 ec9403_4037_1_373

@[reducible] noncomputable def ec9403_4037_1_432 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec9403_4037_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec9403_4037_1_52 ec9403_4037_1_30 ec9403_4037_1_370

@[reducible] noncomputable def ec9403_4037_1_438 :
    SeminormedAddGroup OAI.NumberTheory.Transcendence.Tensor.Plane :=
  @SeminormedAddCommGroup.toSeminormedAddGroup OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.seminormedAddCommGroup ec9403_4037_1_192 (Fin ec9403_4037_1_45) ec9403_4037_1_91 fact_one_le_two_ennreal ec9403_4037_1_60 fun (i : Fin ec9403_4037_1_45) ↦ @NonUnitalSeminormedRing.toSeminormedAddCommGroup Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))

@[reducible] noncomputable def ec9403_4037_1_440 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) ec9403_4037_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) ec9403_4037_1_36 (ec9403_4037_1_288 q p) (ec9403_4037_1_281 q p)

@[reducible] noncomputable def ec9403_4037_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_4037_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec9403_4037_1_21 ec9403_4037_1_361 ec9403_4037_1_161

@[reducible] noncomputable def ec9403_4037_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) ec9403_4037_1_53 ec9403_4037_1_282 ec9403_4037_1_301

@[reducible] noncomputable def ec9403_4037_1_456 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@SeminormedAddGroup.toNorm OAI.NumberTheory.Transcendence.Tensor.Plane ec9403_4037_1_438) X

@[reducible] noncomputable def ec9403_4037_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415

@[reducible] noncomputable def ec9403_4037_1_471 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_456 X)

@[reducible] noncomputable def ec9403_4037_1_482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432

@[reducible] noncomputable def ec9403_4037_1_488 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)

@[reducible] noncomputable def ec9403_4037_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447

@[reducible] noncomputable def ec9403_4037_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_89 ec9403_4037_1_282 ec9403_4037_1_336

@[reducible] noncomputable def ec9403_4037_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_82 ec9403_4037_1_282 ec9403_4037_1_341

@[reducible] noncomputable def ec9403_4037_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_47) :=
  ec9403_4037_1_422 ec9403_4037_1_277

@[reducible] noncomputable def ec9403_4037_1_513 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec9403_4037_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_422 (ec9403_4037_1_285 q p)

@[reducible] noncomputable def ec9403_4037_1_515 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_84 (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)

@[reducible] noncomputable def ec9403_4037_1_516 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_84 (ec9403_4037_1_271 q p) (ec9403_4037_1_396 X)

@[reducible] noncomputable def ec9403_4037_1_518 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_4037_1_516 q p X)

@[reducible] noncomputable def ec9403_4037_1_519 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_516 q p X)

@[reducible] noncomputable def ec9403_4037_1_520 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_515 q p X)

@[reducible] noncomputable def ec9403_4037_1_523 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_18 (ec9403_4037_1_516 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec9403_4037_1_524 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec9403_4037_1_516 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec9403_4037_1_528 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec9403_4037_1_516 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec9403_4037_1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec9403_4037_1_131 ec9403_4037_1_510

@[reducible] noncomputable def ec9403_4037_1_534 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_131 (ec9403_4037_1_513 q p)

@[reducible] noncomputable def ec9403_4037_1_542 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_135) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_135 ec9403_4037_1_27 ec9403_4037_1_503

@[reducible] noncomputable def ec9403_4037_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_146) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_146 ec9403_4037_1_27 ec9403_4037_1_505

@[reducible] noncomputable def ec9403_4037_1_547 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_528 q p X)

@[reducible] noncomputable def ec9403_4037_1_550 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X)

@[reducible] noncomputable def ec9403_4037_1_552 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) ec9403_4037_1_96) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) ec9403_4037_1_96 (ec9403_4037_1_288 q p) ec9403_4037_1_448

@[reducible] noncomputable def ec9403_4037_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_182) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_182 ec9403_4037_1_30 ec9403_4037_1_544

@[reducible] noncomputable def ec9403_4037_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_164) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_164 ec9403_4037_1_30 ec9403_4037_1_542

@[reducible] noncomputable def ec9403_4037_1_575 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)

@[reducible] noncomputable def ec9403_4037_1_579 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_519 q p X) ec9403_4037_1_293

@[reducible] noncomputable def ec9403_4037_1_610 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)

@[reducible] noncomputable def ec9403_4037_1_620 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_456 X) (ec9403_4037_1_516 q p X)

@[reducible] noncomputable def ec9403_4037_1_622 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_54 (ec9403_4037_1_456 X) (ec9403_4037_1_523 q p X)

@[reducible] noncomputable def ec9403_4037_1_623 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec9403_4037_1_2 (ec9403_4037_1_456 X) (ec9403_4037_1_524 q p X)

@[reducible] noncomputable def ec9403_4037_1_634 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec9403_4037_1_37 (ec9403_4037_1_294 q p) (ec9403_4037_1_623 q p X)

@[reducible] noncomputable def ec9403_4037_1_641 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_224) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_224 (ec9403_4037_1_520 q p X) ec9403_4037_1_566

@[reducible] noncomputable def ec9403_4037_1_642 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_199) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_199 (ec9403_4037_1_520 q p X) ec9403_4037_1_565

@[reducible] noncomputable def ec9403_4037_1_651 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_245) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_245 (ec9403_4037_1_286 q p) (ec9403_4037_1_641 q p X)

@[reducible] noncomputable def ec9403_4037_1_652 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_233 (ec9403_4037_1_286 q p) (ec9403_4037_1_642 q p X)

@[reducible] noncomputable def ec9403_4037_1_661 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec9403_4037_1_48 (ec9403_4037_1_610 q p X) (ec9403_4037_1_622 q p X)

@[reducible] noncomputable def ec9403_4037_1_665 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)

@[reducible] noncomputable def ec9403_4037_1_671 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_93) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec9403_4037_1_93 (ec9403_4037_1_610 q p X) (ec9403_4037_1_634 q p X)

@[reducible] noncomputable def ec9403_4037_1_672 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_257) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_257 (ec9403_4037_1_471 X) (ec9403_4037_1_652 q p X)

@[reducible] noncomputable def ec9403_4037_1_673 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_252 (ec9403_4037_1_471 X) (ec9403_4037_1_651 q p X)

@[reducible] noncomputable def ec9403_4037_1_677 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)

@[reducible] noncomputable def ec9403_4037_1_688 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_265) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_265 (ec9403_4037_1_290 q p) (ec9403_4037_1_672 q p X)

@[reducible] noncomputable def ec9403_4037_1_689 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_264) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_264 (ec9403_4037_1_290 q p) (ec9403_4037_1_673 q p X)

@[reducible] noncomputable def ec9403_4037_1_691 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_280) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_280 (ec9403_4037_1_35 q p) (ec9403_4037_1_688 q p X)

@[reducible] noncomputable def ec9403_4037_1_692 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_279) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_279 (ec9403_4037_1_35 q p) (ec9403_4037_1_689 q p X)

@[reducible] noncomputable def ec9403_4037_1_696 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_295 (ec9403_4037_1_306 q p) (ec9403_4037_1_691 q p X)

@[reducible] noncomputable def ec9403_4037_1_697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_296) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_296 (ec9403_4037_1_306 q p) (ec9403_4037_1_692 q p X)

@[reducible] noncomputable def ec9403_4037_1_699 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_308) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_308 (ec9403_4037_1_287 q p) (ec9403_4037_1_697 q p X)

@[reducible] noncomputable def ec9403_4037_1_700 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_303) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_303 (ec9403_4037_1_287 q p) (ec9403_4037_1_696 q p X)

@[reducible] noncomputable def ec9403_4037_1_704 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) ec9403_4037_1_313) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) ec9403_4037_1_313 ec9403_4037_1_373 (ec9403_4037_1_700 q p X)

@[reducible] noncomputable def ec9403_4037_1_707 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)

@[reducible] noncomputable def ec9403_4037_1_719 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_311) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_311 (ec9403_4037_1_519 q p X) (ec9403_4037_1_699 q p X)

@[reducible] noncomputable def ec9403_4037_1_720 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_327) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_327 (ec9403_4037_1_288 q p) (ec9403_4037_1_719 q p X)

@[reducible] noncomputable def ec9403_4037_1_724 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) ec9403_4037_1_337) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) ec9403_4037_1_337 ec9403_4037_1_373 (ec9403_4037_1_720 q p X)

@[reducible] noncomputable def ec9403_4037_1_725 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)

@[reducible] noncomputable def ec9403_4037_1_1000 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_294 q p

@[reducible] noncomputable def ec9403_4037_1_1003 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_523 q p X

@[reducible] noncomputable def ec9403_4037_1_1006 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_665 q p X

@[reducible] noncomputable def ec9403_4037_1_1007 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_610 q p X

@[reducible] noncomputable def ec9403_4037_1_1010 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_622 q p X

@[reducible] noncomputable def ec9403_4037_1_1012 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_677 q p X

@[reducible] noncomputable def ec9403_4037_1_1014 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_634 q p X

@[reducible] noncomputable def ec9403_4037_1_1015 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_518 q p X

@[reducible] noncomputable def ec9403_4037_1_1017 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_524 q p X

@[reducible] noncomputable def ec9403_4037_1_1021 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_547 q p X

@[reducible] noncomputable def ec9403_4037_1_1024 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_516 q p X

@[reducible] noncomputable def ec9403_4037_1_1027 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_620 q p X

@[reducible] noncomputable def ec9403_4037_1_1030 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_528 q p X

@[reducible] noncomputable def ec9403_4037_1_1038 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1003 q p X

@[reducible] noncomputable def ec9403_4037_1_1041 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1030 q p X

@[reducible] noncomputable def ec9403_4037_1_1043 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1024 q p X

@[reducible] noncomputable def ec9403_4037_1_1046 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1006 q p X

@[reducible] noncomputable def ec9403_4037_1_1047 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec9403_4037_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1010 q p X

@[reducible] noncomputable def ec9403_4037_1_1049 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1007 q p X

@[reducible] noncomputable def ec9403_4037_1_1050 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1021 q p X

@[reducible] noncomputable def ec9403_4037_1_1051 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_1000 q p

@[reducible] noncomputable def ec9403_4037_1_1055 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1024 q p X

@[reducible] noncomputable def ec9403_4037_1_1056 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1014 q p X

@[reducible] noncomputable def ec9403_4037_1_1059 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1012 q p X

@[reducible] noncomputable def ec9403_4037_1_1060 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1017 q p X

@[reducible] noncomputable def ec9403_4037_1_1063 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1007 q p X

@[reducible] noncomputable def ec9403_4037_1_1066 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1015 q p X

@[reducible] noncomputable def ec9403_5590_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_8 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec9403_5590_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_2

@[reducible] noncomputable def ec9403_5590_1_22 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_8 q p)

@[reducible] noncomputable def ec9403_5590_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_13

@[reducible] noncomputable def ec9403_5590_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_7

@[reducible] noncomputable def ec9403_5590_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_5590_1_3

@[reducible] noncomputable def ec9403_5590_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_24

@[reducible] noncomputable def ec9403_5590_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_18

@[reducible] noncomputable def ec9403_5590_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_23

@[reducible] noncomputable def ec9403_5590_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_5590_1_22 q p)

@[reducible] noncomputable def ec9403_5590_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_42

@[reducible] noncomputable def ec9403_5590_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_41

@[reducible] noncomputable def ec9403_5590_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_38

@[reducible] noncomputable def ec9403_5590_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_50

@[reducible] noncomputable def ec9403_5590_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) (nat_lit 1) ec9403_5590_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11664))

@[reducible] noncomputable def ec9403_5590_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_47

@[reducible] noncomputable def ec9403_5590_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec9403_5590_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec9403_5590_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) (nat_lit 1) ec9403_5590_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240752))

@[reducible] noncomputable def ec9403_5590_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_49

@[reducible] noncomputable def ec9403_5590_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_51

@[reducible] noncomputable def ec9403_5590_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_56

@[reducible] noncomputable def ec9403_5590_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_53

@[reducible] noncomputable def ec9403_5590_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_62

@[reducible] noncomputable def ec9403_5590_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_64

@[reducible] noncomputable def ec9403_5590_1_76 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_58 (ec9403_5590_1_8 q p)

@[reducible] noncomputable def ec9403_5590_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_75

@[reducible] noncomputable def ec9403_5590_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_73

@[reducible] noncomputable def ec9403_5590_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_82

@[reducible] noncomputable def ec9403_5590_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_79

@[reducible] noncomputable def ec9403_5590_1_91 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_76 q p ec9403_5590_1_29

@[reducible] noncomputable def ec9403_5590_1_92 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_76 q p ec9403_5590_1_20

@[reducible] noncomputable def ec9403_5590_1_93 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_76 q p ec9403_5590_1_21

@[reducible] noncomputable def ec9403_5590_1_94 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_76 q p ec9403_5590_1_26

@[reducible] noncomputable def ec9403_5590_1_95 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_76 q p ec9403_5590_1_25

@[reducible] noncomputable def ec9403_5590_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_87

@[reducible] noncomputable def ec9403_5590_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_88

@[reducible] noncomputable def ec9403_5590_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_5590_1_83

@[reducible] noncomputable def ec9403_5590_1_103 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_91 q p)

@[reducible] noncomputable def ec9403_5590_1_104 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_92 q p)

@[reducible] noncomputable def ec9403_5590_1_106 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_94 q p)

@[reducible] noncomputable def ec9403_5590_1_108 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_95 q p)

@[reducible] noncomputable def ec9403_5590_1_110 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_93 q p)

@[reducible] noncomputable def ec9403_5590_1_112 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_4 (ec9403_5590_1_91 q p)

@[reducible] noncomputable def ec9403_5590_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_4 (ec9403_5590_1_92 q p)

@[reducible] noncomputable def ec9403_5590_1_114 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_4 (ec9403_5590_1_95 q p)

@[reducible] noncomputable def ec9403_5590_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_99

@[reducible] noncomputable def ec9403_5590_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_100

@[reducible] noncomputable def ec9403_5590_1_118 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_5590_1_103 q p)

@[reducible] noncomputable def ec9403_5590_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_4 (ec9403_5590_1_94 q p)

@[reducible] noncomputable def ec9403_5590_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec9403_5590_1_101

@[reducible] noncomputable def ec9403_5590_1_124 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_112 q p)

@[reducible] noncomputable def ec9403_5590_1_125 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_114 q p)

@[reducible] noncomputable def ec9403_5590_1_126 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_119 q p)

@[reducible] noncomputable def ec9403_5590_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_117

@[reducible] noncomputable def ec9403_5590_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_116

@[reducible] noncomputable def ec9403_5590_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_113 q p)

@[reducible] noncomputable def ec9403_5590_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_4 (ec9403_5590_1_114 q p)

@[reducible] noncomputable def ec9403_5590_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_128

@[reducible] noncomputable def ec9403_5590_1_135 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_40 (ec9403_5590_1_93 q p)

@[reducible] noncomputable def ec9403_5590_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_127

@[reducible] noncomputable def ec9403_5590_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_132 q p)

@[reducible] noncomputable def ec9403_5590_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_133

@[reducible] noncomputable def ec9403_5590_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_136

@[reducible] noncomputable def ec9403_5590_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_138

@[reducible] noncomputable def ec9403_5590_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_146

@[reducible] noncomputable def ec9403_5590_1_151 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_40 (ec9403_5590_1_132 q p)

@[reducible] noncomputable def ec9403_5590_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_135 q p ec9403_5590_1_34

@[reducible] noncomputable def ec9403_5590_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_5590_1_162

@[reducible] noncomputable def ec9403_5590_1_171 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_13 (ec9403_5590_1_104 q p) ec9403_5590_1_52

@[reducible] noncomputable def ec9403_5590_1_175 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_151 q p ec9403_5590_1_34

@[reducible] noncomputable def ec9403_5590_1_185 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_7 (ec9403_5590_1_125 q p) ec9403_5590_1_55

@[reducible] noncomputable def ec9403_5590_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_40 ec9403_5590_1_83 (ec9403_5590_1_113 q p)

@[reducible] noncomputable def ec9403_5590_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_135 q p (ec9403_5590_1_113 q p)

@[reducible] noncomputable def ec9403_5590_1_218 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_5590_1_212 q p)

@[reducible] noncomputable def ec9403_5590_1_219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_212 q p)

@[reducible] noncomputable def ec9403_5590_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9403_5590_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec9403_5590_1_3 ec9403_5590_1_162 ec9403_5590_1_54

@[reducible] noncomputable def ec9403_5590_1_221 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_36 (ec9403_5590_1_119 q p) (ec9403_5590_1_119 q p)

@[reducible] noncomputable def ec9403_5590_1_228 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) (nat_lit 1) (ec9403_5590_1_212 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64))

@[reducible] noncomputable def ec9403_5590_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_40 (ec9403_5590_1_208 q p)

@[reducible] noncomputable def ec9403_5590_1_235 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_151 q p (ec9403_5590_1_119 q p)

@[reducible] noncomputable def ec9403_5590_1_244 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_5590_1_235 q p)

@[reducible] noncomputable def ec9403_5590_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec9403_5590_1_235 q p)

@[reducible] noncomputable def ec9403_5590_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9403_5590_1_27 ec9403_5590_1_220

@[reducible] noncomputable def ec9403_5590_1_253 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_40 (ec9403_5590_1_221 q p)

@[reducible] noncomputable def ec9403_5590_1_257 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_234 q p ec9403_5590_1_34

@[reducible] noncomputable def ec9403_5590_1_265 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_253 q p ec9403_5590_1_34

@[reducible] noncomputable def ec9403_5590_1_266 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_23 ec9403_5590_1_101 (ec9403_5590_1_171 q p)

@[reducible] noncomputable def ec9403_5590_1_269 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_24 ec9403_5590_1_101 (ec9403_5590_1_185 q p)

@[reducible] noncomputable def ec9403_5590_1_276 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_234 q p (ec9403_5590_1_93 q p)

@[reducible] noncomputable def ec9403_5590_1_279 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_5590_1_244 q p) ec9403_5590_1_121

@[reducible] noncomputable def ec9403_5590_1_283 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec9403_5590_1_221 q p) (ec9403_5590_1_114 q p)

@[reducible] noncomputable def ec9403_5590_1_287 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_253 q p (ec9403_5590_1_132 q p)

@[reducible] noncomputable def ec9403_5590_1_291 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_234 q p (ec9403_5590_1_152 q p)

@[reducible] noncomputable def ec9403_5590_1_301 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_253 q p (ec9403_5590_1_175 q p)

@[reducible] noncomputable def ec9403_5590_1_308 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_38 (ec9403_5590_1_126 q p) (ec9403_5590_1_269 q p)

@[reducible] noncomputable def ec9403_5590_1_329 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_5590_1_235 q p) (ec9403_5590_1_235 q p)

@[reducible] noncomputable def ec9403_5590_1_332 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec9403_5590_1_2 (ec9403_5590_1_235 q p) (ec9403_5590_1_228 q p)

@[reducible] noncomputable def ec9403_5590_1_337 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_42 (ec9403_5590_1_219 q p) (ec9403_5590_1_266 q p)

@[reducible] noncomputable def ec9403_5590_1_339 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_50 (ec9403_5590_1_106 q p) (ec9403_5590_1_308 q p)

@[reducible] noncomputable def ec9403_5590_1_341 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec9403_5590_1_18 (ec9403_5590_1_112 q p) (ec9403_5590_1_332 q p)

@[reducible] noncomputable def ec9403_5590_1_349 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_47 (ec9403_5590_1_124 q p) (ec9403_5590_1_337 q p)

@[reducible] noncomputable def ec9403_5590_1_350 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_36 (ec9403_5590_1_276 q p) (ec9403_5590_1_283 q p)

@[reducible] noncomputable def ec9403_5590_1_352 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_51 (ec9403_5590_1_108 q p) (ec9403_5590_1_339 q p)

@[reducible] noncomputable def ec9403_5590_1_363 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_53 ec9403_5590_1_170 (ec9403_5590_1_349 q p)

@[reducible] noncomputable def ec9403_5590_1_366 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_62) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_62 (ec9403_5590_1_244 q p) (ec9403_5590_1_352 q p)

@[reducible] noncomputable def ec9403_5590_1_367 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_64 (ec9403_5590_1_103 q p) (ec9403_5590_1_363 q p)

@[reducible] noncomputable def ec9403_5590_1_371 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_75 (ec9403_5590_1_22 q p) (ec9403_5590_1_367 q p)

@[reducible] noncomputable def ec9403_5590_1_372 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_73 (ec9403_5590_1_124 q p) (ec9403_5590_1_366 q p)

@[reducible] noncomputable def ec9403_5590_1_373 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_79 ec9403_5590_1_17 (ec9403_5590_1_371 q p)

@[reducible] noncomputable def ec9403_5590_1_375 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_88 ec9403_5590_1_15 (ec9403_5590_1_373 q p)

@[reducible] noncomputable def ec9403_5590_1_376 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec9403_5590_1_41 (ec9403_5590_1_350 q p) (ec9403_5590_1_341 q p)

@[reducible] noncomputable def ec9403_5590_1_378 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_82 ec9403_5590_1_170 (ec9403_5590_1_372 q p)

@[reducible] noncomputable def ec9403_5590_1_379 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_100) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_100 (ec9403_5590_1_110 q p) (ec9403_5590_1_375 q p)

@[reducible] noncomputable def ec9403_5590_1_381 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_87) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_87 (ec9403_5590_1_103 q p) (ec9403_5590_1_378 q p)

@[reducible] noncomputable def ec9403_5590_1_382 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_117 ec9403_5590_1_16 (ec9403_5590_1_379 q p)

@[reducible] noncomputable def ec9403_5590_1_383 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec9403_5590_1_49 (ec9403_5590_1_276 q p) (ec9403_5590_1_376 q p)

@[reducible] noncomputable def ec9403_5590_1_385 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_99 (ec9403_5590_1_22 q p) (ec9403_5590_1_381 q p)

@[reducible] noncomputable def ec9403_5590_1_388 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_116 ec9403_5590_1_17 (ec9403_5590_1_385 q p)

@[reducible] noncomputable def ec9403_5590_1_389 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_127) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_127 (ec9403_5590_1_130 q p) (ec9403_5590_1_382 q p)

@[reducible] noncomputable def ec9403_5590_1_391 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_128 ec9403_5590_1_15 (ec9403_5590_1_388 q p)

@[reducible] noncomputable def ec9403_5590_1_392 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11664) ec9403_5590_1_136) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11664) ec9403_5590_1_136 ec9403_5590_1_14 (ec9403_5590_1_389 q p)

@[reducible] noncomputable def ec9403_5590_1_393 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_133) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_133 ec9403_5590_1_16 (ec9403_5590_1_391 q p)

@[reducible] noncomputable def ec9403_5590_1_394 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) ec9403_5590_1_56 (ec9403_5590_1_287 q p) (ec9403_5590_1_383 q p)

@[reducible] noncomputable def ec9403_5590_1_395 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11664) ec9403_5590_1_140 (ec9403_5590_1_392 q p)

@[reducible] noncomputable def ec9403_5590_1_410 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec9403_5590_1_63 (ec9403_5590_1_394 q p)

@[reducible] noncomputable def ec9403_5590_1_420 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_138) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_138 (ec9403_5590_1_137 q p) (ec9403_5590_1_393 q p)

@[reducible] noncomputable def ec9403_5590_1_423 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240752) ec9403_5590_1_146) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240752) ec9403_5590_1_146 ec9403_5590_1_14 (ec9403_5590_1_420 q p)

@[reducible] noncomputable def ec9403_5590_1_426 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240752) ec9403_5590_1_150 (ec9403_5590_1_423 q p)

@[reducible] noncomputable def ec9403_5590_1_690 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_276 q p

@[reducible] noncomputable def ec9403_5590_1_691 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_287 q p

@[reducible] noncomputable def ec9403_5590_1_693 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec9403_5590_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_341 q p

@[reducible] noncomputable def ec9403_5590_1_695 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_350 q p

@[reducible] noncomputable def ec9403_5590_1_696 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_5590_1_112 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Mirror
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror sites in the pulse
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

@[reducible] noncomputable def ec14636_1774_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_0

@[reducible] noncomputable def ec14636_1774_1_14 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1774_1_5 q p)

@[reducible] noncomputable def ec14636_1774_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec14636_1774_1_6

@[reducible] noncomputable def ec14636_1774_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_13

@[reducible] noncomputable def ec14636_1774_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_24

@[reducible] noncomputable def ec14636_1774_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_27

@[reducible] noncomputable def ec14636_1774_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7259824))

@[reducible] noncomputable def ec14636_1774_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec14636_1774_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec14636_1774_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_29

@[reducible] noncomputable def ec14636_1774_1_36 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_33 (ec14636_1774_1_5 q p)

@[reducible] noncomputable def ec14636_1774_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_34

@[reducible] noncomputable def ec14636_1774_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_37

@[reducible] noncomputable def ec14636_1774_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_38

@[reducible] noncomputable def ec14636_1774_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_36 q p ec14636_1774_1_15

@[reducible] noncomputable def ec14636_1774_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_0 ec14636_1774_1_8 ec14636_1774_1_30

@[reducible] noncomputable def ec14636_1774_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_36 q p ec14636_1774_1_12

@[reducible] noncomputable def ec14636_1774_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_40

@[reducible] noncomputable def ec14636_1774_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec14636_1774_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1774_1_44 q p)

@[reducible] noncomputable def ec14636_1774_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1774_1_42 q p)

@[reducible] noncomputable def ec14636_1774_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec14636_1774_1_72

@[reducible] noncomputable def ec14636_1774_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_13 ec14636_1774_1_46 ec14636_1774_1_43

@[reducible] noncomputable def ec14636_1774_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec14636_1774_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec14636_1774_1_6 ec14636_1774_1_72 ec14636_1774_1_31

@[reducible] noncomputable def ec14636_1774_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1774_1_17 ec14636_1774_1_84

@[reducible] noncomputable def ec14636_1774_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_24 ec14636_1774_1_10 ec14636_1774_1_82

@[reducible] noncomputable def ec14636_1774_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_27 ec14636_1774_1_9 ec14636_1774_1_92

@[reducible] noncomputable def ec14636_1774_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_29 ec14636_1774_1_7 ec14636_1774_1_102

@[reducible] noncomputable def ec14636_1774_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_34 (ec14636_1774_1_47 q p) ec14636_1774_1_111

@[reducible] noncomputable def ec14636_1774_1_115 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_37 (ec14636_1774_1_14 q p) (ec14636_1774_1_113 q p)

@[reducible] noncomputable def ec14636_1774_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_38 (ec14636_1774_1_49 q p) (ec14636_1774_1_115 q p)

@[reducible] noncomputable def ec14636_1774_1_123 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7259824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7259824) ec14636_1774_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7259824) ec14636_1774_1_40 ec14636_1774_1_75 (ec14636_1774_1_119 q p)

@[reducible] noncomputable def ec14636_1774_1_125 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7259824) ec14636_1774_1_45 (ec14636_1774_1_123 q p)

@[reducible] noncomputable def ec14636_1774_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_49 q p

@[reducible] noncomputable def ec14636_1774_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_47 q p

@[reducible] noncomputable def ec14636_1774_1_167 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_42 q p

@[reducible] noncomputable def ec14636_1774_1_168 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1774_1_44 q p

@[reducible] noncomputable def ec14636_1937_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_5 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec14636_1937_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_12 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1937_1_5 q p)

@[reducible] noncomputable def ec14636_1937_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_3

@[reducible] noncomputable def ec14636_1937_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec14636_1937_1_6

@[reducible] noncomputable def ec14636_1937_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_15

@[reducible] noncomputable def ec14636_1937_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_23

@[reducible] noncomputable def ec14636_1937_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_27

@[reducible] noncomputable def ec14636_1937_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1394064))

@[reducible] noncomputable def ec14636_1937_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec14636_1937_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec14636_1937_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_29

@[reducible] noncomputable def ec14636_1937_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_34

@[reducible] noncomputable def ec14636_1937_1_37 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_32 (ec14636_1937_1_5 q p)

@[reducible] noncomputable def ec14636_1937_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_36

@[reducible] noncomputable def ec14636_1937_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_38

@[reducible] noncomputable def ec14636_1937_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_37 q p ec14636_1937_1_14

@[reducible] noncomputable def ec14636_1937_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_3 ec14636_1937_1_10 ec14636_1937_1_30

@[reducible] noncomputable def ec14636_1937_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_37 q p ec14636_1937_1_13

@[reducible] noncomputable def ec14636_1937_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_41

@[reducible] noncomputable def ec14636_1937_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec14636_1937_1_48 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1937_1_42 q p)

@[reducible] noncomputable def ec14636_1937_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec14636_1937_1_44 q p)

@[reducible] noncomputable def ec14636_1937_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec14636_1937_1_72

@[reducible] noncomputable def ec14636_1937_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_15 ec14636_1937_1_46 ec14636_1937_1_43

@[reducible] noncomputable def ec14636_1937_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec14636_1937_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec14636_1937_1_6 ec14636_1937_1_72 ec14636_1937_1_31

@[reducible] noncomputable def ec14636_1937_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec14636_1937_1_17 ec14636_1937_1_84

@[reducible] noncomputable def ec14636_1937_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_23 ec14636_1937_1_9 ec14636_1937_1_82

@[reducible] noncomputable def ec14636_1937_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_27 ec14636_1937_1_8 ec14636_1937_1_92

@[reducible] noncomputable def ec14636_1937_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_29 ec14636_1937_1_7 ec14636_1937_1_102

@[reducible] noncomputable def ec14636_1937_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_34 (ec14636_1937_1_49 q p) ec14636_1937_1_111

@[reducible] noncomputable def ec14636_1937_1_115 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_36 (ec14636_1937_1_12 q p) (ec14636_1937_1_113 q p)

@[reducible] noncomputable def ec14636_1937_1_119 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_38 (ec14636_1937_1_48 q p) (ec14636_1937_1_115 q p)

@[reducible] noncomputable def ec14636_1937_1_123 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1394064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1394064) ec14636_1937_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1394064) ec14636_1937_1_41 ec14636_1937_1_75 (ec14636_1937_1_119 q p)

@[reducible] noncomputable def ec14636_1937_1_128 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1394064) ec14636_1937_1_45 (ec14636_1937_1_123 q p)

@[reducible] noncomputable def ec14636_1937_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_48 q p

@[reducible] noncomputable def ec14636_1937_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_44 q p

@[reducible] noncomputable def ec14636_1937_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_49 q p

@[reducible] noncomputable def ec14636_1937_1_168 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec14636_1937_1_42 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

/-! ### Gap separation -/

variable {P}

@[reducible] noncomputable def ec9761_2956_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_3

@[reducible] noncomputable def ec9761_2956_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9761_2956_1_4

@[reducible] noncomputable def ec9761_2956_1_18 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_2 q p)

@[reducible] noncomputable def ec9761_2956_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_16

@[reducible] noncomputable def ec9761_2956_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_24

@[reducible] noncomputable def ec9761_2956_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_29

@[reducible] noncomputable def ec9761_2956_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec9761_2956_1_32 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) (nat_lit 1) ec9761_2956_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640))

@[reducible] noncomputable def ec9761_2956_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_30

@[reducible] noncomputable def ec9761_2956_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_35

@[reducible] noncomputable def ec9761_2956_1_39 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9761_2956_1_34 (ec9761_2956_1_2 q p)

@[reducible] noncomputable def ec9761_2956_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_38

@[reducible] noncomputable def ec9761_2956_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_40

@[reducible] noncomputable def ec9761_2956_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9761_2956_1_39 q p ec9761_2956_1_14

@[reducible] noncomputable def ec9761_2956_1_45 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9761_2956_1_39 q p ec9761_2956_1_13

@[reducible] noncomputable def ec9761_2956_1_46 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9761_2956_1_39 q p ec9761_2956_1_12

@[reducible] noncomputable def ec9761_2956_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_43

@[reducible] noncomputable def ec9761_2956_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec9761_2956_1_15 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec9761_2956_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_46 q p)

@[reducible] noncomputable def ec9761_2956_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_44 q p)

@[reducible] noncomputable def ec9761_2956_1_52 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_45 q p)

@[reducible] noncomputable def ec9761_2956_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec9761_2956_1_46 q p)

@[reducible] noncomputable def ec9761_2956_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_47

@[reducible] noncomputable def ec9761_2956_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_54

@[reducible] noncomputable def ec9761_2956_1_56 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_53 q p)

@[reducible] noncomputable def ec9761_2956_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_55

@[reducible] noncomputable def ec9761_2956_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_57

@[reducible] noncomputable def ec9761_2956_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_3 ec9761_2956_1_48 ec9761_2956_1_32

@[reducible] noncomputable def ec9761_2956_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9761_2956_1_70

@[reducible] noncomputable def ec9761_2956_1_80 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec9761_2956_1_12 → Real) P (@OfNat.ofNat (Fin ec9761_2956_1_12) (nat_lit 0) (@Fin.instOfNat ec9761_2956_1_12 (@Nat.instNeZeroSucc ec9761_2956_1_15) (nat_lit 0)))

@[reducible] noncomputable def ec9761_2956_1_83 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_80 P)

@[reducible] noncomputable def ec9761_2956_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec9761_2956_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec9761_2956_1_4 ec9761_2956_1_70 ec9761_2956_1_31

@[reducible] noncomputable def ec9761_2956_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9761_2956_1_17 ec9761_2956_1_95

@[reducible] noncomputable def ec9761_2956_1_112 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_16 (ec9761_2956_1_56 q p) ec9761_2956_1_73

@[reducible] noncomputable def ec9761_2956_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9761_2956_1_45 q p) (ec9761_2956_1_80 P)

@[reducible] noncomputable def ec9761_2956_1_114 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_2956_1_113 q p P)

@[reducible] noncomputable def ec9761_2956_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_24 (ec9761_2956_1_49 q p) (ec9761_2956_1_112 q p)

@[reducible] noncomputable def ec9761_2956_1_146 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_29 (ec9761_2956_1_114 q p P) (ec9761_2956_1_132 q p)

@[reducible] noncomputable def ec9761_2956_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_30 (ec9761_2956_1_52 q p) (ec9761_2956_1_146 q p P)

@[reducible] noncomputable def ec9761_2956_1_154 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_35 (ec9761_2956_1_83 P) (ec9761_2956_1_152 q p P)

@[reducible] noncomputable def ec9761_2956_1_155 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_38 (ec9761_2956_1_51 q p) (ec9761_2956_1_154 q p P)

@[reducible] noncomputable def ec9761_2956_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_40 (ec9761_2956_1_18 q p) (ec9761_2956_1_155 q p P)

@[reducible] noncomputable def ec9761_2956_1_158 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_43) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_43 ec9761_2956_1_75 (ec9761_2956_1_156 q p P)

@[reducible] noncomputable def ec9761_2956_1_160 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_47 ec9761_2956_1_8 (ec9761_2956_1_158 q p P)

@[reducible] noncomputable def ec9761_2956_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_54 ec9761_2956_1_9 (ec9761_2956_1_160 q p P)

@[reducible] noncomputable def ec9761_2956_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_55 ec9761_2956_1_10 (ec9761_2956_1_161 q p P)

@[reducible] noncomputable def ec9761_2956_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec9761_2956_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec9761_2956_1_57 ec9761_2956_1_7 (ec9761_2956_1_163 q p P)

@[reducible] noncomputable def ec9761_2956_1_168 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec9761_2956_1_58 (ec9761_2956_1_164 q p P)

@[reducible] noncomputable def ec9761_2956_1_279 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9761_2956_1_44 q p

@[reducible] noncomputable def ec9761_2956_1_281 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9761_2956_1_113 q p P

@[reducible] noncomputable def ec9761_3869_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_93 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec9761_3869_1_22 → Real) P (@OfNat.ofNat (Fin ec9761_3869_1_22) (nat_lit 0) (@Fin.instOfNat ec9761_3869_1_22 (@Nat.instNeZeroSucc ec9761_3869_1_17) (nat_lit 0)))

@[reducible] noncomputable def ec9761_3869_1_96 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9761_3869_1_93 P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

@[reducible] noncomputable def ec52440_971_1_3 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec52440_971_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_12 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_3 q p)

@[reducible] noncomputable def ec52440_971_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_4

@[reducible] noncomputable def ec52440_971_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec52440_971_1_5

@[reducible] noncomputable def ec52440_971_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_13

@[reducible] noncomputable def ec52440_971_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_23

@[reducible] noncomputable def ec52440_971_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_28

@[reducible] noncomputable def ec52440_971_1_30 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24651920))

@[reducible] noncomputable def ec52440_971_1_31 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec52440_971_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec52440_971_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_29

@[reducible] noncomputable def ec52440_971_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_34

@[reducible] noncomputable def ec52440_971_1_38 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_32 (ec52440_971_1_3 q p)

@[reducible] noncomputable def ec52440_971_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_37

@[reducible] noncomputable def ec52440_971_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_39

@[reducible] noncomputable def ec52440_971_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_38 q p ec52440_971_1_16

@[reducible] noncomputable def ec52440_971_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_38 q p ec52440_971_1_11

@[reducible] noncomputable def ec52440_971_1_45 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_38 q p ec52440_971_1_17

@[reducible] noncomputable def ec52440_971_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec52440_971_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_42

@[reducible] noncomputable def ec52440_971_1_48 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_45 q p)

@[reducible] noncomputable def ec52440_971_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_43 q p)

@[reducible] noncomputable def ec52440_971_1_51 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_44 q p)

@[reducible] noncomputable def ec52440_971_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_47

@[reducible] noncomputable def ec52440_971_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Inv.inv Real Real.instInv (ec52440_971_1_44 q p)

@[reducible] noncomputable def ec52440_971_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_52

@[reducible] noncomputable def ec52440_971_1_55 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_53 q p)

@[reducible] noncomputable def ec52440_971_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_54

@[reducible] noncomputable def ec52440_971_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_56

@[reducible] noncomputable def ec52440_971_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_4 ec52440_971_1_46 ec52440_971_1_30

@[reducible] noncomputable def ec52440_971_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec52440_971_1_70

@[reducible] noncomputable def ec52440_971_1_79 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin ec52440_971_1_11) (fun (x : Fin ec52440_971_1_11) ↦ Real) (Fin.fintype ec52440_971_1_11) fun (i : Fin ec52440_971_1_11) ↦ Real.norm) P

@[reducible] noncomputable def ec52440_971_1_82 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_79 P)

@[reducible] noncomputable def ec52440_971_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec52440_971_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec52440_971_1_5 ec52440_971_1_70 ec52440_971_1_31

@[reducible] noncomputable def ec52440_971_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec52440_971_1_15 ec52440_971_1_94

@[reducible] noncomputable def ec52440_971_1_111 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_13 (ec52440_971_1_55 q p) ec52440_971_1_71

@[reducible] noncomputable def ec52440_971_1_112 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec52440_971_1_45 q p) (ec52440_971_1_79 P)

@[reducible] noncomputable def ec52440_971_1_113 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec52440_971_1_112 q p P)

@[reducible] noncomputable def ec52440_971_1_133 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_23 (ec52440_971_1_51 q p) (ec52440_971_1_111 q p)

@[reducible] noncomputable def ec52440_971_1_146 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_28 (ec52440_971_1_113 q p P) (ec52440_971_1_133 q p)

@[reducible] noncomputable def ec52440_971_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_29 (ec52440_971_1_48 q p) (ec52440_971_1_146 q p P)

@[reducible] noncomputable def ec52440_971_1_154 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_34) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_34 (ec52440_971_1_82 P) (ec52440_971_1_152 q p P)

@[reducible] noncomputable def ec52440_971_1_155 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_37 (ec52440_971_1_50 q p) (ec52440_971_1_154 q p P)

@[reducible] noncomputable def ec52440_971_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_39 (ec52440_971_1_12 q p) (ec52440_971_1_155 q p P)

@[reducible] noncomputable def ec52440_971_1_158 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_42 ec52440_971_1_74 (ec52440_971_1_156 q p P)

@[reducible] noncomputable def ec52440_971_1_160 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_47 ec52440_971_1_8 (ec52440_971_1_158 q p P)

@[reducible] noncomputable def ec52440_971_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_52 ec52440_971_1_7 (ec52440_971_1_160 q p P)

@[reducible] noncomputable def ec52440_971_1_163 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_54 ec52440_971_1_9 (ec52440_971_1_161 q p P)

@[reducible] noncomputable def ec52440_971_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24651920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24651920) ec52440_971_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24651920) ec52440_971_1_56 ec52440_971_1_10 (ec52440_971_1_163 q p P)

@[reducible] noncomputable def ec52440_971_1_168 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24651920) ec52440_971_1_58 (ec52440_971_1_164 q p P)

@[reducible] noncomputable def ec52440_971_1_280 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_53 q p

@[reducible] noncomputable def ec52440_971_1_281 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec52440_971_1_43 q p

@[reducible] noncomputable def ec52440_971_1_285 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec52440_971_1_112 q p P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Foundation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

namespace Initial

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

variable {n}

/-- Variant with extra copies of `A`. -/
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd

/-- Revealing the mirror vector at (-1,1). -/
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)

open scoped Classical

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_SeedDepth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth lower bounds during pulse propagation

Basic interface objects:

* `Depth.Supports`: holdings supply depth lower bounds.
* `Params.seedBase`: depth to be assumed on the input.
* `Params.seedDep`: resulting depth at all the main nodes.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

/-- Cell holdings are reflected in a depth model. -/
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support

namespace Resonance.Params

variable (p : Params q)

/-- Probe-depth target for the pulse input. -/
def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0

/-- Probe-depth target at every node of degree `i`. -/
def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0

end Resonance.Params
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_PsiPL
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The conditioning profile is PL
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp [g, eq, F]

/-- Postcompose a PL function with the conditioning profile. -/
def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩

@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Target
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Region of boosted depth

The aperture slopes will be a subset. The statement allows slope down
to 1 (inclusive), slightly beyond the range used in Lemma t:transfer.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

/-- Horizontal range (in coordinate per degree) and slope range
where the boost is proved. -/
def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}

/-- Boosted depth on the target region, zero off it. -/
def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor

variable {S X Y K : Type}

structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)

variable {L : Layout S X} {M : Layout S Y}

/-- Their product. -/
def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x

/-- One matrix per site. -/
abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)

/-- Applying matrices: restriction X→Y. -/
def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)

/-- One leg at each site. -/
abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Coordinates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout dictionary checked

We use the leg, support, locality and restriction calculus of the
tensor library throughout.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Function

variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}

theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)

theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Blocks
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separation into blocks

Continuing the multiplexing and padding techniques of
Tensor/Flat/Profile (`Block.extract` etc.), Tensor/Flat/Laws.
Also compare the tensor semiring in OAI/LinearAlgebra/SpectralBooks
(a different formalism).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X Y : Type} [Field K] {L : Layout S X} {M : Layout S Y}

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_local : (cart _).Local (cart _) (embedBlock A j) := by
  intro s x y h i he
  simp [embedBlock,h i he]

lemma reads_block (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s := by
  intro i j x y hx hy e
  exact (block_site A i _ hx s).symm.trans
    ((congrArg Sigma.fst (e s rfl)).trans (block_site A j _ hy s))

end Disjoint

/-! ## Multiplexing -/

section
variable [Fintype S] [Fintype X] [Fintype J]

lemma send_sum (f : LegMaps K L M) (t : J → X → K) :
    send f (∑ j, t j) = ∑ j, send f (t j) := by
  funext y
  simp only [send, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma send_congr {f g : LegMaps K L M} (t : X → K)
    (h : ∀ s x y, t x ≠ 0 → f.entry s (x,y) = g.entry s (x,y)) :
    send f t = send g t := by
  funext y
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : t x = 0
  · simp [hx]
  exact congrArg _ (Finset.prod_congr rfl (fun s _ => h s x y hx))

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Spectrum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points and the semiring
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S I X : Type} [Field K]

/-- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

open scoped NNReal

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

set_option exponentiation.threshold 6000

namespace Separator.Fast

variable (s : Scale)

abbrev Q := s.B (10^902)

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrade to wires

An asymptotically lossless relaying procedure on powers of tensors.
We show that the price of labels in a tight profile is given exactly
by mean width. Crucially, the relay uses integral coefficients with
controlled magnitude, so we can later transport mesh obstructions
with acceptable tolerances.

The atomic step is a cap (see Geometry and Mask): add a site to
a label and simultaneously extract a wire, paying the change in
prescribed cost via TP.

To upgrade, add two sufficiently far opposite points then drop the
original label sites, leaving only wires. This suffices by geometry
of width in the plane.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

/-- A tensor on a layout. -/
structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ

attribute [instance] Reso.fin Reso.ne

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T

/-! ### Reduction to wires -/

end Reso

open Reso
namespace Cap

def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _

/-! ### Tight prices -/

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end


