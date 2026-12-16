-- Prove2me | Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
-- name    : OAIQ846ER000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:25:45.702108+00:00
-- url     : https://prove2.me/theorems/2a6cd47b-6a77-5251-9a9e-fe0ea673d258
-- title:
--   Definitions bundle OAIQ846ER000 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1983 declarations of OpenAI's Lean: 948 definitions, 100 inductive types or structures, 107 instances and 828 theorems. The definitions and types are `Finsupp.choose`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `MvPolynomial.L1Aux.addNorm`, `MvPolynomial.hasse`, `MvPolynomial.hasseSeries`, `MvPolynomial.l1`, `MvPolynomial.radiusWeight`, `MvPolynomial.translate`, `OAI.LinearAlgebra.SpectralBooks.DiagonalPriceLawsOn`, `OAI.LinearAlgebra.SpectralBooks.DiminishingIncrements`, `OAI.LinearAlgebra.SpectralBooks.HasTangentMeanWidth`, `OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodular`, `OAI.LinearAlgebra.SpectralBooks.IsTangentPriceAt`, `OAI.LinearAlgebra.SpectralBooks.JointlyConvexPrice`, `OAI.LinearAlgebra.SpectralBooks.JointlyConvexPriceOn`, `OAI.LinearAlgebra.SpectralBooks.centeredSites`, `OAI.LinearAlgebra.SpectralBooks.gaussianAbsProfile`, `OAI.LinearAlgebra.SpectralBooks.meanWidth`, `OAI.LinearAlgebra.SpectralBooks.normalConeAtZero`, `OAI.LinearAlgebra.SpectralBooks.sphereSupport`, `OAI.LinearAlgebra.SpectralBooks.support`, `OAI.LinearAlgebra.SpectralBooks.triangleSupports`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.damp`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.normIntegral`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.radius`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.line`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.IsReduction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.Relevant`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.catalyst`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.catalystPrice`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Law`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Reach`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend.Valid`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend.piece`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend.value`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Covered` and 1008 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Arch_Bose`, `ExtendedRiemannHypothesis_Activation_Arch_Summable`, `ExtendedRiemannHypothesis_Activation_Extraction_Amplify`, `ExtendedRiemannHypothesis_Activation_Extraction_Box`, `ExtendedRiemannHypothesis_Activation_Extraction_Cap`, `ExtendedRiemannHypothesis_Activation_Extraction_Cover`, `ExtendedRiemannHypothesis_Activation_Extraction_Reduction`, `ExtendedRiemannHypothesis_Activation_Extraction_Residue`, `ExtendedRiemannHypothesis_Activation_Extraction_Statement`, `ExtendedRiemannHypothesis_Activation_Extraction_Tent`, `ExtendedRiemannHypothesis_Activation_Gain_Bend`, `ExtendedRiemannHypothesis_Activation_Gain_Path`, `ExtendedRiemannHypothesis_Activation_Gain_Perturb`, `ExtendedRiemannHypothesis_Activation_Gain_Statement`, `ExtendedRiemannHypothesis_Activation_Gain_Thermal`, `ExtendedRiemannHypothesis_Activation_Gain_VTag`, `ExtendedRiemannHypothesis_Activation_Gain_Variation`, `ExtendedRiemannHypothesis_Activation_Gain_Window`, `ExtendedRiemannHypothesis_Activation_High_Batch`, `ExtendedRiemannHypothesis_Activation_High_Eligible`, `ExtendedRiemannHypothesis_Activation_High_Install`, `ExtendedRiemannHypothesis_Activation_High_Parameters`, `ExtendedRiemannHypothesis_Activation_High_Repeat`, `ExtendedRiemannHypothesis_Activation_High_Schedule`, `ExtendedRiemannHypothesis_Activation_High_Statement`, `ExtendedRiemannHypothesis_Activation_High_Tents`, `ExtendedRiemannHypothesis_Activation_Low_Local`, `ExtendedRiemannHypothesis_Activation_Low_Near`, `ExtendedRiemannHypothesis_Activation_Low_Net`, `ExtendedRiemannHypothesis_Activation_Low_Reach`, `ExtendedRiemannHypothesis_Activation_Low_Statement`, `ExtendedRiemannHypothesis_Activation_Low_Tune`, `ExtendedRiemannHypothesis_Activation_MaskPrice_Defs`, `ExtendedRiemannHypothesis_Activation_Sample`, `ExtendedRiemannHypothesis_Activation_Sensor_Defs`, `ExtendedRiemannHypothesis_Activation_Sensor_Law`, `ExtendedRiemannHypothesis_Activation_Sensor_Mask`, `ExtendedRiemannHypothesis_Activation_Sensor_ProductFormula`, `ExtendedRiemannHypothesis_Activation_Sensor_Tent`, `ExtendedRiemannHypothesis_Activation_Statement`, `ExtendedRiemannHypothesis_Activation_Transfer_Defs`, `ExtendedRiemannHypothesis_Angular_Defs`, `ExtendedRiemannHypothesis_Clock_Bits_Chunks`, `ExtendedRiemannHypothesis_Clock_Bits_Expansion`, `ExtendedRiemannHypothesis_Clock_Bits_Statement`, `ExtendedRiemannHypothesis_Clock_Formula_API`, `ExtendedRiemannHypothesis_Clock_Formula_Expr`, `ExtendedRiemannHypothesis_Clock_Formula_Packed`, `ExtendedRiemannHypothesis_Clock_Formula_Rep`, `ExtendedRiemannHypothesis_Clock_Geometry_Frame`, `ExtendedRiemannHypothesis_Clock_Params`, `ExtendedRiemannHypothesis_Clock_Window_API`, `ExtendedRiemannHypothesis_Clock_Window_Definitions`, `ExtendedRiemannHypothesis_Clock_Window_Series`, `ExtendedRiemannHypothesis_Comparison_Aperture`, `ExtendedRiemannHypothesis_Comparison_CoreTest`, `ExtendedRiemannHypothesis_Comparison_Gain`, `ExtendedRiemannHypothesis_Comparison_LowSignal`, `ExtendedRiemannHypothesis_Comparison_TagTest`, `ExtendedRiemannHypothesis_LFunction_EulerFactors`, `ExtendedRiemannHypothesis_LFunction_Nonvanishing`, `ExtendedRiemannHypothesis_Label_Holds`, `ExtendedRiemannHypothesis_Label_Read`, `ExtendedRiemannHypothesis_Label_Shares`, `ExtendedRiemannHypothesis_Pressure_Bose_Bridge`, `ExtendedRiemannHypothesis_Pressure_Bose_Coeff`, `ExtendedRiemannHypothesis_Pressure_Bose_Defs`, `ExtendedRiemannHypothesis_Pressure_Bose_Face`, `ExtendedRiemannHypothesis_Pressure_Bose_Law`, `ExtendedRiemannHypothesis_Pressure_Bose_Press`, `ExtendedRiemannHypothesis_Pressure_Bose_Pricing`, `ExtendedRiemannHypothesis_Pressure_Bose_Shift`, `ExtendedRiemannHypothesis_Pressure_Bose_Signal`, `ExtendedRiemannHypothesis_Pressure_Bose_Weight`, `ExtendedRiemannHypothesis_Pressure_Exchange_Cover`, `ExtendedRiemannHypothesis_Pressure_Exchange_Defs`, `ExtendedRiemannHypothesis_Pressure_Exchange_Sides`, `ExtendedRiemannHypothesis_Pressure_Exchange_SimpleMask`, `ExtendedRiemannHypothesis_Pressure_Mask_Affine`, `ExtendedRiemannHypothesis_Pressure_Mask_Apply`, `ExtendedRiemannHypothesis_Pressure_Mask_Basic`, `ExtendedRiemannHypothesis_Pressure_Mask_Defs`, `ExtendedRiemannHypothesis_Pressure_Mask_Proof`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofBox`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofExtrusion`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofModel`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofRegular`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofScalar`, `ExtendedRiemannHypothesis_Pressure_Mask_Reindex`, `ExtendedRiemannHypothesis_Pressure_Measure_Defs`, `ExtendedRiemannHypothesis_Pressure_Measure_Hinge`, `ExtendedRiemannHypothesis_Pressure_Measure_Hyperbolic`, `ExtendedRiemannHypothesis_Pressure_Measure_Projection`, `ExtendedRiemannHypothesis_Pressure_PL_Basic`, `ExtendedRiemannHypothesis_Pressure_PL_Conv`, `ExtendedRiemannHypothesis_Pressure_PL_Cvx`, `ExtendedRiemannHypothesis_Pressure_PL_FinSup`, `ExtendedRiemannHypothesis_Pressure_PL_Match`, `ExtendedRiemannHypothesis_Pressure_PL_Pair`, `ExtendedRiemannHypothesis_Pressure_Sector_Defs`, `ExtendedRiemannHypothesis_Pressure_Sector_Law`, `ExtendedRiemannHypothesis_Pressure_Sector_Word`, `ExtendedRiemannHypothesis_Pressure_Tag_ArtinHasse`, `ExtendedRiemannHypothesis_Pressure_Tag_Basic`, `ExtendedRiemannHypothesis_Pressure_Tag_Defs`, `ExtendedRiemannHypothesis_Pressure_Tag_Rescale`, `ExtendedRiemannHypothesis_Price_Defs`, `ExtendedRiemannHypothesis_Price_Geometry_Axis`, `ExtendedRiemannHypothesis_Price_Geometry_Base`, `ExtendedRiemannHypothesis_Price_Geometry_Cell`, `ExtendedRiemannHypothesis_Price_Geometry_Decompose`, `ExtendedRiemannHypothesis_Price_Geometry_Lattice`, `ExtendedRiemannHypothesis_Price_ProductFormula`, `ExtendedRiemannHypothesis_Price_View_Basic`, `ExtendedRiemannHypothesis_Price_View_Cost`, `ExtendedRiemannHypothesis_Price_View_Defs`, `ExtendedRiemannHypothesis_Price_View_Expansion`, `ExtendedRiemannHypothesis_Price_View_Push`, `ExtendedRiemannHypothesis_Primes_Band`, `ExtendedRiemannHypothesis_Primes_Chebotarev`, `ExtendedRiemannHypothesis_Primes_Digit_Defs`, `ExtendedRiemannHypothesis_Primes_Dirichlet`, `ExtendedRiemannHypothesis_Primes_Excess`, `ExtendedRiemannHypothesis_Primes_Frob`, `ExtendedRiemannHypothesis_Primes_Scale`, `ExtendedRiemannHypothesis_Read_Mask`, `ExtendedRiemannHypothesis_Read_Profile`, `ExtendedRiemannHypothesis_Reflection_FrobRead_Cover`, `ExtendedRiemannHypothesis_Resonance_Birth_Defs`, `ExtendedRiemannHypothesis_Resonance_Birth_Ops`, `ExtendedRiemannHypothesis_Resonance_Birth_Read`, `ExtendedRiemannHypothesis_Resonance_Birth_Square`, `ExtendedRiemannHypothesis_Resonance_Seed_Sector`, `SpectralBooks_EuclideanPrice`, `SpectralBooks_Increment`, `SpectralBooks_LocalPatch`, `SpectralBooks_MinkowskiSupport`, `SpectralBooks_PatchPrice`, `SpectralBooks_PlacementConvexity`, `SpectralBooks_TriangleDensity`, `SpectralBooks_Width`, `SpectralBooks_WidthPartition`, `Transcendence_Arith_Adele_Defs`, `Transcendence_Arith_Arch`, `Transcendence_Arith_Artin_Complex`, `Transcendence_Arith_Artin_Defs`, `Transcendence_Arith_Artin_Euler`, `Transcendence_Arith_Artin_Galois`, `Transcendence_Arith_CFT_Char`, `Transcendence_Arith_CFT_Hecke`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Local_Action`, `Transcendence_Arith_Local_Basic`, `Transcendence_Arith_Local_Defs`, `Transcendence_Arith_Local_Place`, `Transcendence_Arith_Local_Pointed`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Below`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Relative`, `Transcendence_Arith_Place_Residue`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Basic`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Defs`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Price`.
--
--   **Imports.** It imports the published bundle `Def_HeckeArtinLFunctions`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER003`, `OAIQ846ER004`, `OAIQ846ER005`, `OAIQ846ER006`, `OAIQ846ER007`, `OAIQ846ER008`, `OAIQ846ER010`, `OAIQ846ER011`, `OAIQ846ER012` and `OAIQ846ER044`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.lowOK_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.freq_pos_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_99_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.bits_thm_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.formulaThm_q846`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kdiv_q846` and `ec4519_5863_1_269_q846`; the proof of `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.decimal_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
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
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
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
import Mathlib.Probability.Distributions.Gaussian.Fernique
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.WithTop
import Definitions.hex_b9.hex_42.Def_HeckeArtinLFunctions

section
-- module Solutions.OAIQ846ER.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_MvPolynomial_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]


@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

end MvPolynomial
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_MvPolynomial_Norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

/-- Weight of a monomial at a nonnegative polyradius. -/
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity

@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]

@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

end Radius

/-- Triangle inequality for any subadditive function. -/
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

namespace L1Aux

-- Construct additive seminorm first; multiplicativity bound by expanding both factors.
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)

lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]

lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)

end L1Aux

/-- Weighted ℓ¹ seminorm on polynomials. -/
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r

@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..

@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]

@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..

@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]

end Weighted

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Summable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute summability for a polynomial coefficient array

Archimedean input to the activation cost estimate. Give each row (variable)
and tap (power) a budget. The hypothesis is that the polynomial defining each
tap has weighted ℓ¹ norm, at row radii given by exponentiating their budgets,
strictly less than the exponential of that tap's budget. Then all the
coefficients of all products of tap powers are summable after adjustment
for the budgets.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real

variable {X I R : Type*} [Fintype X] [Fintype I] [CommRing R]

open scoped NNReal

/-- The exponential radius of a budget. -/
@[expose] noncomputable def radius (x : ℝ) : ℝ≥0 := ⟨exp x, exp_nonneg _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Defs
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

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

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance instNormedFieldCompletion : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance instAlgebraCompletion : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance instCharZeroCompletion : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance instCompleteSpaceCompletion : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance instIsUltrametricDistCompletionFin (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance instIsUltrametricDistCompletionPlace (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

variable {S S' X Y Z I K : Type}

namespace Layout

@[ext]
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

@[simp, refl]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x

theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h

theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k

/-- Everything at a single site. -/
def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Canonical layout on trivial formats. -/
def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩

def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩

/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩

/-- Rename or merge sites. -/
def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial

@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end Layout

/-! ## Tensor products -/

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ("EP", e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_ProductFormula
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

namespace Price

/-- Euclidean magnitude at an infinite place. -/
def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)

/-- The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)

end Price

variable {A : Type} [Field A]

namespace ColdPrice

/-- A thermal sample above a fixed place of K.
`av` is the valuation *with* the parameter included. -/
structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

/-- Product formula for one number field. -/
def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T

end ColdPrice

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Value
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance instSubsingletonPPlaceRat : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

end Place

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Padic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance instNormedAlgebraPadicCompletionPlace : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance instFiniteDimensionalPadicCompletionPlace : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/-- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

/-- A chosen embedding into an algebraic closure of ℚ_p. -/
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val

@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Word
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

/-- Degree tuple. The split into two blocks is convenient in applications (row and tap
powers). -/
abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)

/-- Degree words in `n` copies with total `d`. -/
structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d

namespace Word

variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}

instance instCoeFunForallFin : CoeFun (Word n d) (fun _ => Fin n → D) := ⟨Word.val⟩

@[ext]
theorem ext {a b : Word n d} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

attribute [simp] sum_eq

theorem le [PartialOrder D] [CanonicallyOrderedAdd D] (a : Word n d) (i : Fin n) :
    a i ≤ d :=
  (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ a j)) (Finset.mem_univ i)).trans_eq a.sum_eq

theorem finite [PartialOrder D] [CanonicallyOrderedAdd D] [LocallyFiniteOrderBot D] :
    Finite (Word n d) :=
  .of_injective (fun a i => (⟨a i, a.le i⟩ : Set.Iic d)) <|
    fun _ _ h => ext (fun i => congrArg Subtype.val (congrFun h i))

instance instFiniteDeg {X I : Type*} {d : Deg X I} : Finite (Word n d) := by
  classical
  exact finite

end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout_Basic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext s x y
  simp

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  ext; exact Iff.rfl

/-! ## Local maps -/

/-! ## Decomposition into site indices -/

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance instNonemptyLeg [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Defs
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View (S X : Type) where
  /-- At each site, agreement of the available information. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

@[ext]
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

/-- Sites with some information. -/
def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

theorem finite_supp (V : View S X) : V.supp.Finite := V.fin

theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩

@[refl, simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x

@[symm]
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

/-- The value is available at `s`: a function of the local data. -/
def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

/-- Weak to strong information order. -/
instance instPartialOrder : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

/-- Bottom: no information. -/
instance instOrderBot : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

/-- Supremum: combined information. -/
instance instSemilatticeSup : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

/-- A single site gets a signal. -/
def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl

/-- A finite set of sites all get a signal. -/
def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl

/-- A single site gets the whole label. -/
def atom (s : S) (X : Type) : View S X := copy s id

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Also give the whole label at zero. -/
def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X

@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl

/-- Relabel the data via a function. -/
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

/-- Rename/merge sites. -/
def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

/-- Product labels. -/
def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd

@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl

/-- Product labels indexed by a finite type. -/
def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)

@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl

/-- Power labels. -/
def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V

@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl

/-- A factor computable as a product of local factors. -/
def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

/-- Every finite layout gives a view. -/
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Expansion
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout completion of a view

The tensor determined by a view V on X and coefficients T : X → K
is the sum over X of the coefficients times the basis vectors indexed at
each site by the local information there. Here we give the precise
construction. This yields a tensor on the free combination of the data
at each site. It is typically sparse when V carries redundant shares;
if V doesn't separate then some X terms can contribute to the same entry.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X Y K : Type}

/-- Push an array of coefficients along a map by summing along fibers.
Intended for finite types. -/
def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x

variable (V : View S X)

/-- Each local coordinate is indexed by what can be observed at its site. -/
def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩

/-- The product space of independently possible observations. -/
def Space : Type := ∀ s, Quotient (V.setoid s)

instance instFiniteSpace [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)

/-- Sitewise observation of a label. -/
def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x

/-- Completion to a layout, the product layout on the tuple of observations. -/
def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩

@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩

/-- The tensor: sum of weighted basis vectors indexed by observations. -/
def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Cost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price of tensors presented by views
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

/-- Price of the corresponding tensor. -/
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

/-- Price with the full central label, coefficients all one. A real number
when X nonempty; we use the dummy real value 0 if X empty.
We center automatically even if not done in the view argument. -/
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Defs
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sectors and pressure
## Definitions

Graded arrays are placed tensors with two blocks of infinite *degree* legs, each
indexed by `ℕ`, carrying additive degree scores. Their ordinary legs use a centered
label system, matching the application to Bose systems.

*Sectors* are finite tensors with fixed degree totals across any number of copies.
Pressure is the supremum of sector rates over **all** finite powers and sectors;
we use unmarked arrays only. (In the tag argument a scalar can be used in place
of a formal marker.)

Follows ERH §8.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor Graded

/-- A graded array. Parameters:
* `K` the coefficient type.
* `L` indexes the classical labels in a centered label tensor. `label` gives the
  view; full knowledge at 0 is implicit, i.e. added automatically in `sectorView`.
* `X` and `I` index the degree legs (row legs and tap legs respectively).
* Labels and leg types `L, X, I` should be finite.

`coeff l d` is the entry at label `l` and degree tuple `d`. In interpreting as a
placed tensor, ordinary leg combinations incompatible with any label have entries
equal to zero. -/
@[ext]
structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K

namespace Graded

variable {K L X I : Type} (a : Graded K L X I)

/-- Sector entries at `n` labels and a degree word. -/
def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)

variable [Finite X] [Finite I]

/-- Placement of the degree legs only. -/
def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)

@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl

/-- Sector placement, with label leg at zero. -/
def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}

/-- Unscored price of a sector. -/
def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)

/-- Sector rate, only used when `n > 0` and sector nonzero. -/
def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n

/-- Supremum of rates on nonzero sectors. May be infinite. -/
def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)

end Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩

@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  ext; simp

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

@[gcongr]
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)

@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  ext; simp

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  ext; simp

@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  ext; simp

/-! ## Label changes and site changes -/

@[gcongr]
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

@[gcongr]
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  ext; simp

@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  ext; simp

/-! ## Products -/

@[gcongr]
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)

/-! ## Centering -/

section
variable [Zero S]

@[gcongr]
theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _

@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _

end

/-! ## Separation -/

@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]

@[gcongr]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

end


/-! ## Expansion -/

variable {S : Type}

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  ext; simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

section
variable [AddCommMonoid K]

@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Pricing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices to evaluate pressures

Packages a coefficient ring map with unit-ball image with an ordinary plane price.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Data to evaluate the pressure of Bose systems with coefficients in `R` (and weights
over the possibly larger field `K`). The integral-map condition is needed so tap-rule
operations remain valid when the price charges for scalars. -/
structure Pricing (R K : Type) [CommRing R] [Field K] where
  v : AbsoluteValue K ℝ
  price : PlanePrice v
  map : R →+* K
  integral (r : R) : v (map r) ≤ 1

variable {R K : Type} [CommRing R] [Field K]

/-- Evaluate pressure with coefficients already in a field, using a cold price. -/
def ColdPrice.pricing (P : ColdPrice K) : Pricing K K where
  v := trivAV K
  price := P.toPrice
  map := .id K
  integral r := by
    classical
    change (if r = 0 then 0 else (1 : ℝ)) ≤ 1
    split <;> simp

/-- Change coefficient ring. -/
def Pricing.comp {R' : Type} [CommRing R'] (P : Pricing R K) (f : R' →+* R) : Pricing R' K where
  v := P.v
  price := P.price
  map := P.map.comp f
  integral r := P.integral (f r)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Signal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Signals over the coefficient ring `R`, indexed by labels `L`, in row variables `X`. -/
abbrev Signal (R L X : Type) [CommRing R] := L → MvPolynomial X R

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/-- Include ordinary signals (functions on labels) as signals. -/
def C : (L → R) →ₐ[R] Signal R L X :=
  AlgHom.pi fun l =>
    (Algebra.ofId R (MvPolynomial X R)).comp (Pi.evalAlgHom R _ l)

/-- A row variable as a signal. -/
def var (x : X) : Signal R L X := fun _ => MvPolynomial.X x

/-- Rename row variables. -/
def rename (f : X → Y) : Signal R L X →ₐ[R] Signal R L Y :=
  AlgHom.pi fun l => (MvPolynomial.rename f).comp (Pi.evalAlgHom R _ l)

/-- Change the coefficient ring. -/
def map (f : R →+* S) : Signal R L X →+* Signal S L X :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)

/-- Pull back on labels. -/
def comap (f : L' → L) : Signal R L X →ₐ[R] Signal R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

@[simp]
theorem rename_C (f : X → Y) (z : L → R) : rename f (C z) = C z :=
  funext fun _ => MvPolynomial.rename_C _ _

@[simp]
theorem rename_var (f : X → Y) (x : X) :
    rename (R := R) (L := L) f (var x) = var (f x) :=
  funext fun _ => MvPolynomial.rename_X _ _

@[simp]
theorem map_C (f : R →+* S) (z : L → R) : map (X := X) f (C z) = C (f ∘ z) :=
  funext fun _ => MvPolynomial.map_C _ _

@[simp]
theorem map_var (f : R →+* S) (x : X) : map (L := L) f (var x) = var x :=
  funext fun _ => MvPolynomial.map_X _ _

@[simp]
theorem comap_C (f : L' → L) (z : L → R) : comap (X := X) f (C z) = C (z ∘ f) := rfl

@[simp]
theorem comap_var (f : L' → L) (x : X) : comap (R := R) f (var x) = var x := rfl

/-- A linear combination, with constant coefficients. -/
def lin {ι : Type} [Fintype ι] (a : ι → R) (z : ι → Signal R L X) : Signal R L X :=
  ∑ i, a i • z i

@[simp]
theorem rename_lin {ι : Type} [Fintype ι] (f : X → Y)
    (a : ι → R) (z : ι → Signal R L X) :
    rename f (lin a z) = lin a (fun i => rename f (z i)) := by
  simp [lin]

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Weight
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weights

Weights used with Bose systems: one power series for each label.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Weights used with a Bose system with labels `L`, over coefficient ring `R`,
in row variables `X`. -/
abbrev BoseWeight (R L X : Type) [CommRing R] := L → MvPowerSeries X R

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/-- Rename row variables. -/
def rename [Finite X] (f : X → Y) : BoseWeight R L X →ₐ[R] BoseWeight R L Y :=
  AlgHom.pi fun l => (MvPowerSeries.rename f).comp (Pi.evalAlgHom R _ l)

/-- Change the coefficient ring. -/
def map (f : R →+* S) : BoseWeight R L X →+* BoseWeight S L X :=
  RingHom.pi fun l => (MvPowerSeries.map f).comp (Pi.evalRingHom _ l)

/-- Pull back on labels. -/
def comap (f : L' → L) : BoseWeight R L X →ₐ[R] BoseWeight R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

/-- Product weight for systems with independent labels and rows. -/
def prod [Finite X] [Finite Y] (w : BoseWeight R L X) (u : BoseWeight R L' Y) :
    BoseWeight R (L × L') (X ⊕ Y) :=
  comap Prod.fst (rename Sum.inl w) * comap Prod.snd (rename Sum.inr u)

@[simp]
theorem prod_one_one [Finite X] [Finite Y] :
    prod (R := R) (L := L) (L' := L') (X := X) (Y := Y) 1 1 = 1 := by
  simp [prod]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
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

/-- A site with intercept, as in "Coefficients and powers". -/
@[ext]
structure Pair where
  /-- Position in the plane. -/
  site : Plane
  /-- Intercept. -/
  b : ℝ

namespace Pair

def toProd : Pair ≃ Plane × ℝ where
  toFun p := (p.site, p.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup Pair := toProd.normedAddCommGroup
instance instNormedSpaceReal : NormedSpace ℝ Pair := toProd.addEquiv.normedSpace ℝ

/-- Product coordinates as a linear isometry (max norm). -/
def prodIso : Pair ≃ₗᵢ[ℝ] Plane × ℝ where
  toLinearEquiv := toProd.addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

@[simp] lemma prodIso_apply (p : Pair) : prodIso p = (p.site, p.b) := rfl
@[simp] lemma prodIso_symm_apply (x) : prodIso.symm x = ⟨x.1,x.2⟩ := rfl

variable (p q : Pair) (r : ℝ) (P : Plane)

@[simp] lemma zero_site : (0 : Pair).site = 0 := rfl
@[simp] lemma zero_b : (0 : Pair).b = 0 := rfl
@[simp] lemma add_site : (p + q).site = p.site + q.site := rfl
@[simp] lemma add_b : (p + q).b = p.b + q.b := rfl
@[simp] lemma neg_site : (-p).site = -p.site := rfl
@[simp] lemma neg_b : (-p).b = -p.b := rfl
@[simp] lemma sub_site : (p - q).site = p.site - q.site := rfl
@[simp] lemma sub_b : (p - q).b = p.b - q.b := rfl
@[simp] lemma smul_site : (r • p).site = r • p.site := rfl
@[simp] lemma smul_b : (r • p).b = r • p.b := rfl

section
variable {X : Type*} [TopologicalSpace X]

@[fun_prop] lemma continuous_site {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).site) := (prodIso.continuous.comp hf).fst

@[fun_prop] lemma continuous_b {f : X → Pair} (hf : Continuous f) :
    Continuous (fun x => (f x).b) := (prodIso.continuous.comp hf).snd

@[fun_prop] lemma continuous_mk {f : X → Plane} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Pair.mk (f x) (g x)) :=
  prodIso.symm.continuous.comp (hf.prodMk hg)

end

/-- Affine evaluation. -/
def eval (p : Pair) (P : Plane) : ℝ := ⟪p.site, P⟫ + p.b
instance instCoeFunForallPlaneReal : CoeFun Pair (fun _ => Plane → ℝ) := ⟨eval⟩

lemma apply_def : p P = ⟪p.site, P⟫ + p.b := rfl

@[simp] lemma mk_apply (x : Plane) (b : ℝ) (P : Plane) :
    Pair.mk x b P = ⟪x, P⟫ + b := rfl

@[simp] lemma apply_zero : p 0 = p.b := by simp [apply_def]
@[simp] lemma zero_apply : (0 : Pair) P = 0 := by simp [apply_def]

@[simp] lemma add_apply : (p + q) P = p P + q P := by
  simp only [apply_def, add_site, add_b, inner_add_left]
  ring

@[simp] lemma neg_apply : (-p) P = -p P := by
  simp only [apply_def, neg_site, neg_b, inner_neg_left]
  ring

@[simp] lemma sub_apply : (p - q) P = p P - q P := by simp [sub_eq_add_neg]

@[simp] lemma smul_apply : (r • p) P = r * p P := by
  simp [apply_def, real_inner_smul_left, mul_add]

@[fun_prop] lemma continuous_apply {X : Type*} [TopologicalSpace X]
    {f : X → Pair} {g : X → Plane} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  simp_rw [apply_def]
  fun_prop

/-- Linear eval at a fixed momentum. -/
def evalLinear (P : Plane) : Pair →ₗ[ℝ] ℝ where
  toFun p := p P
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

/-- Linear map returning site. -/
def siteLinear : Pair →ₗ[ℝ] Plane where
  toFun := site
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map returning intercept. -/
def bLinear : Pair →ₗ[ℝ] ℝ where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P p = p P := rfl
@[simp] lemma siteLinear_apply : siteLinear p = p.site := rfl
@[simp] lemma bLinear_apply : bLinear p = p.b := rfl

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (p : ι → Pair) (P : Plane) :
    (∑ i ∈ s, p i) P = ∑ i ∈ s, p i P := map_sum (evalLinear P) p s

@[simp] lemma sum_site (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).site = ∑ i ∈ s, (p i).site := map_sum siteLinear p s

@[simp] lemma sum_b (s : Finset ι) (p : ι → Pair) :
    (∑ i ∈ s, p i).b = ∑ i ∈ s, (p i).b := map_sum bLinear p s

/-- At scale `t > 0`, displayed profile corresponds to physical profile. -/
def rescale (p : Pair) (t : ℝ) : Pair := ⟨p.site, p.b / t⟩

@[simp] lemma rescale_site : (p.rescale r).site = p.site := rfl
@[simp] lemma rescale_b : (p.rescale r).b = p.b / r := rfl

@[simp] lemma rescale_one : p.rescale 1 = p := by
  exact Pair.ext rfl (div_one _)

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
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

/-- Generated from affine functions by max and min. -/
inductive IsPL : (Plane → ℝ) → Prop
  | pair (p : Pair) : IsPL p
  | sup {f g} : IsPL f → IsPL g → IsPL (f ⊔ g)
  | inf {f g} : IsPL f → IsPL g → IsPL (f ⊓ g)

namespace IsPL

variable {f g : Plane → ℝ}

lemma zero : IsPL 0 := by
  convert pair 0
  ext; simp

lemma add (hf : IsPL f) (hg : IsPL g) : IsPL (f + g) := by
  induction hf with
  | pair p =>
    induction hg with
    | pair q =>
      convert pair (p + q)
      ext; simp
    | sup _ _ h k => rw [add_sup]; exact h.sup k
    | inf _ _ h k => rw [add_inf]; exact h.inf k
  | sup _ _ h k => rw [sup_add]; exact h.sup k
  | inf _ _ h k => rw [inf_add]; exact h.inf k

lemma neg (hf : IsPL f) : IsPL (-f) := by
  induction hf with
  | pair p =>
    convert pair (-p)
    ext; simp
  | sup _ _ h k => rw [neg_sup]; exact h.inf k
  | inf _ _ h k => rw [neg_inf]; exact h.sup k

lemma smul_nonneg (hf : IsPL f) {c : ℝ} (hc : 0 ≤ c) : IsPL (c • f) := by
  induction hf with
  | pair p =>
    convert pair (c • p)
    ext; simp
  | sup _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ hc
  | inf _ _ h k =>
    convert h.inf k
    ext; exact mul_min_of_nonneg _ _ hc

lemma smul (hf : IsPL f) (c : ℝ) : IsPL (c • f) := by
  rcases le_total 0 c with h | h
  · exact hf.smul_nonneg h
  · simpa using (hf.smul_nonneg (neg_nonneg.mpr h)).neg

lemma sub (hf : IsPL f) (hg : IsPL g) : IsPL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end IsPL

/-- The vector lattice of piecewise affine functions on the momentum plane. -/
structure PL where
  toFun : Plane → ℝ
  prop : IsPL toFun

instance instFunLikePLPlaneReal : FunLike PL Plane ℝ where
  coe := PL.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- A pair as a PL function. -/
def Pair.pl (p : Pair) : PL := ⟨p, .pair p⟩

@[simp] lemma Pair.pl_apply (p : Pair) (P : Plane) : p.pl P = p P := rfl

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

@[ext] lemma ext {f g : PL} (h : ∀ P, f P = g P) : f = g := DFunLike.ext _ _ h

@[simp] lemma mk_apply (g : Plane → ℝ) (h) (P) : PL.mk g h P = g P := rfl

lemma isPL : IsPL f := f.prop

instance instZero : Zero PL := ⟨⟨0, .zero⟩⟩
instance instAdd : Add PL := ⟨fun f g => ⟨_, f.isPL.add g.isPL⟩⟩
instance instNeg : Neg PL := ⟨fun f => ⟨_, f.isPL.neg⟩⟩
instance instSub : Sub PL := ⟨fun f g => ⟨_, f.isPL.sub g.isPL⟩⟩
instance instSMulReal : SMul ℝ PL := ⟨fun c f => ⟨_, f.isPL.smul c⟩⟩
instance instSMulNat : SMul ℕ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isPL.smul n⟩⟩
instance instSMulInt : SMul ℤ PL :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Int.cast_smul_eq_zsmul] using f.isPL.smul n⟩⟩

instance instAddCommGroup : AddCommGroup PL :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleReal : Module ℝ PL :=
  Function.Injective.module ℝ
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : PL →+ (Plane → ℝ))
    DFunLike.coe_injective (fun _ _ => rfl)

instance instMax : Max PL := ⟨fun f g => ⟨_, f.isPL.sup g.isPL⟩⟩
instance instMin : Min PL := ⟨fun f g => ⟨_, f.isPL.inf g.isPL⟩⟩
instance instLE : LE PL := ⟨fun f g => ∀ P, f P ≤ g P⟩
instance instLT : LT PL := ⟨fun f g => ⇑f < ⇑g⟩

instance instDistribLattice : DistribLattice PL :=
  DFunLike.coe_injective.distribLattice DFunLike.coe Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_apply : (0 : PL) P = 0 := rfl
@[simp] lemma add_apply : (f + g) P = f P + g P := rfl
@[simp] lemma neg_apply : (-f) P = -f P := rfl
@[simp] lemma sub_apply : (f - g) P = f P - g P := rfl
@[simp] lemma smul_apply : (c • f) P = c * f P := rfl
@[simp] lemma nsmul_apply (n : ℕ) : (n • f) P = n • f P := rfl
@[simp] lemma zsmul_apply (n : ℤ) : (n • f) P = n • f P := rfl
@[simp] lemma sup_apply : (f ⊔ g) P = max (f P) (g P) := rfl
@[simp] lemma inf_apply : (f ⊓ g) P = min (f P) (g P) := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid PL where
  add_le_add_left _ _ h c P := add_le_add_left (h P) (c P)

/-- Linear evaluation. -/
def evalLinear (P : Plane) : PL →ₗ[ℝ] ℝ where
  toFun f := f P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation as a lattice homomorphism. -/
def evalLat (P : Plane) : LatticeHom PL ℝ where
  toFun f := f P
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P f = f P := rfl
@[simp] lemma evalLat_apply : evalLat P f = f P := rfl

section
variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (f : ι → PL) (P : Plane) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := map_sum (evalLinear P) f s

@[simp] lemma sup'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.sup' hs f P = s.sup' hs (fun i => f i P) := map_finset_sup' (evalLat P) hs f

@[simp] lemma inf'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL) (P : Plane) :
    s.inf' hs f P = s.inf' hs (fun i => f i P) := map_finset_inf' (evalLat P) hs f

end

/-- Constant profile. -/
def const (c : ℝ) : PL := ⟨fun _ => c, by
  convert IsPL.pair ⟨0, c⟩ using 1
  all_goals try with_reducible_and_instances rfl
  ext; simp⟩

@[simp] lemma const_apply : const c P = c := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl

/-- Lattice induction for PL functions. -/
@[elab_as_elim]
lemma induction {motive : PL → Prop} (f : PL)
    (pair : ∀ p : Pair, motive p.pl)
    (sup : ∀ f g, motive f → motive g → motive (f ⊔ g))
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  rcases f with ⟨f, h⟩
  induction h with
  | pair p => exact pair p
  | sup _ _ h k => exact sup _ _ h k
  | inf _ _ h k => exact inf _ _ h k

/-- Precompose by a scalar map. -/
def preScale (f : PL) (t : ℝ) : PL := ⟨fun P => f (t • P), by
  induction f using PL.induction with
  | pair p =>
    convert IsPL.pair ⟨t • p.site, p.b⟩ using 1
    all_goals try with_reducible_and_instances rfl
    ext; simp [Pair.apply_def, real_inner_smul_right, real_inner_smul_left]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k⟩

@[simp] lemma preScale_apply : f.preScale c P = f (c • P) := rfl

/-- Change displayed to physical profile at scale `t > 0`. -/
def rescale (f : PL) (t : ℝ) : PL := t⁻¹ • f.preScale t

@[simp] lemma rescale_apply : f.rescale c P = f (c • P) / c :=
  (div_eq_inv_mul ..).symm

@[simp] lemma rescale_one : f.rescale 1 = f := by ext; simp

/-- Convex PL: represented by a finite maximum of pairs. -/
def Cvx (f : PL) : Prop :=
  ∃ (s : Finset Pair) (hs : s.Nonempty), f = s.sup' hs Pair.pl

/-- Homogeneous of degree 1 under scaling by nonnegative reals. -/
def Homog (f : PL) : Prop :=
  ∀ (a : ℝ), 0 ≤ a → ∀ P, f (a • P) = a * f P

/-- Infimal convolution `f * g` bounded below at zero. -/
def FiniteConv (f g : PL) : Prop :=
  ∃ M, ∀ P, M ≤ f P + g (-P)

instance instInhabited : Inhabited PL := ⟨0⟩

/-- Infimal convolution (to be used only when `FiniteConv` holds). -/
def «conv» (f g : PL) : PL :=
  Classical.epsilon fun h =>
    (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
    (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)

end PL

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma cvx : p.pl.Cvx :=
  ⟨{p}, Finset.singleton_nonempty _, by simp⟩

@[simp] lemma pl_zero : (0 : Pair).pl = 0 := by ext; simp
lemma pl_add : (p + q).pl = p.pl + q.pl := by ext; simp
lemma pl_neg : (-p).pl = -p.pl := by ext; simp

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bose systems and taps

Definitions from ERH's "Coefficients and powers" and "Masks and the cost of a read".
Taps and reads are inductive predicates describing the **free** taps derivable in
a given system. Their pressure properties will be proved in subsequent modules.

Systems are defined over a coefficient ring `R`. A pricing maps coefficients
integrally into a priced field `K`. For cold price applications we can simply take
`R = K`; in general coefficients in `R` can be used freely.

## Indices and scales

We index rows by `X` and classical labels by `L`, with `L` nonempty and both finite
(at theorems that require this). The system contains a finite indexing type for
the taps. The row and tap locations are *pairs* (site plus intercept). These are
displayed, not physical: to take pressure at a scale `t > 0`, divide intercepts by
`t`. For a tap leg, the score is the physical intercept; for a row leg, it's minus
the physical intercept.

Weights (when used) are supplied at pressure evaluation, not a field of the system.
This includes the exponential weights in the local argument.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A Bose system. It specifies a centered label view, rows (for coefficient
extraction), and taps requesting powers of specified polynomials. -/
structure Bose (R L X : Type) [CommRing R] where
  /-- Classical data. Always implicitly centered as well, with full label held at
  the origin regardless of whether `label` itself records this. -/
  label : View Plane L
  /-- Row locations. -/
  row : X → Pair
  /-- Tap index. -/
  I : Type
  [fin : Finite I]
  /-- Tap locations. -/
  loc : I → Pair
  /-- Tap contents. -/
  tap : I → Signal R L X

attribute [instance] Bose.fin

namespace Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]

/-! ## Taps and reads -/

/-- Tap rules: `T.Taps z a` says that a tap of signal `z` at pair `a` is
available by finitely many such rules. -/
inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩

/-- A read: multiple tap reads combined by sums (taking minimum of profiles) and
alternatives for the same signal (taking maximum). -/
inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g

/-- "Read by taps" (stronger than `Read`): the profile is convex PL, thus a finite
maximum of pairs, and taps are available for the constituents without decomposition
as sums. -/
def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a

/-- Embedding of systems, preserving all available taps and reads; `T` is the
weaker one. Renames rows by `f`. -/
structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)

/-! ## Operations -/

/-- System consisting of classical data only. -/
def empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim

/-- Add some taps. -/
def addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z

/-- Add one tap. -/
def addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)

/-- Add fresh rows. -/
def addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)

/-- Change the coefficient ring. -/
def map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)

/-- Pull back on labels. -/
def comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)

/-- Change the classical data. -/
def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }

/-- Product of independent systems. -/
def prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))

/-- Change row and tap locations. -/
def place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }

/-- Linear model: a system consisting of rows and taps of linear forms in those rows.
No requirement here on intercepts. -/
def model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Press
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pressure of a Bose system

Coefficients, scores, and pressure (definitions). The user-facing `press` evaluates
a Bose system under a pricing, using a specified scale and optionally a formal-series
weight.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)

/-- Score at given degrees: summed intercepts (negative on rows),
divided by scale `t` to get physical units. -/
def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]

/-- Product of powers requested at taps. -/
def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n

/-- The underlying graded array, over the system's coefficient ring. -/
def graded (t : ℝ) (w : BoseWeight R L X) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := MvPowerSeries.coeff d.1 (w l * ↑(T.powers d.2 l))

/-- Pressure of a Bose system at pricing `P`, scale `t` (normally positive),
and weight `w` (by default the constant 1). -/
def press [Finite L] [Finite X] (P : Pricing R K) (t : ℝ)
    (w : BoseWeight K L X := 1) : EReal :=
  ((T.map P.map).graded t w).pressure P.price

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Coeff
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities on coefficients and scores
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Bose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula on a Bose system with budgets for the rows and taps

As an archimedean growth hypothesis we use weighted ℓ¹ bounds just on the
finitely many tap polynomials. The absolute summability lemma then lets us
use the product formula at pressure level.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

/-- Absolute value on integral coefficients. -/
@[expose] def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

/-- Dampen intercepts proportionally to budgets. -/
@[expose] def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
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

/-- For elements of rings of integers (or `ℤ`), a bound at every embedding.
The ring-generic form makes it easy to use, e.g., on `ℤ` and `𝓞 K` together;
of course for some rings (e.g., a finite field) it would hold vacuously. -/
def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h

/-- Main-term log width per digit. -/
def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K

/-- Data attached to a fixed digit prime.
`p` is the ideal over the rational prime `q`, generated by `α = β 1`.
`β j` generates the `j`th ideal power and is balanced at infinity. It needn't
equal the `j`th power of `α`. `red j` reduces to a canonical cyclic ring,
with `rep j` bounded-width representatives. The constant in the width
bounds is bundled data for easy use, fixed once the prime is fixed.
(In the construction it could be taken uniform in the prime.) -/
structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  p : HeightOneSpectrum (𝓞 K)
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  span_β (j) : Ideal.span {β j} = p.asIdeal ^ j
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  ker_red (j) : RingHom.ker (red j) = p.asIdeal ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖

namespace DigitPrime

attribute [simp] β_zero red_rep

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

instance instFactPrimeQ : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩

/-- Main-term log width per digit. -/
abbrev c : ℝ := digitCost K P.q

/-- The residue map to the prime field. -/
def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Box
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic data for the catalyst

Chapter 11 (extraction in characteristic zero). Tables of boxes, budgets
and shared scalars, keeping exactly the properties needed for interpolation.
We use boxes cut out by log width (`WidthLE`) rather than basis coordinates.
For small relative enlargement, pigeonhole among many successive boxes;
a crude log-cardinality estimate suffices.
-/

open Filter Real

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- * `B`: amplifier copy count;
* `W`: allowed output values;
* `C`: shared interpolation scalars (enough points for all `B` copies);
* `Z`: catalyst box;
* `Z'`: enlarged box for the affine combinations.

`C` and `W` are also finite subsets in the same ring to simplify notation. -/
structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'

section
namespace Box

variable {R : Type*} [CommRing R] (b : Box R)

instance instNonemptySubtypeMemFinsetW : Nonempty b.W := b.nonempty_W.to_subtype
instance instNonemptySubtypeMemFinsetZ : Nonempty b.Z := b.nonempty_Z.to_subtype

/-- A catalyst plus the output times the shared scalar, in the enlarged alphabet. -/
@[expose] def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩

end Box

end

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_FinSup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite nonempty extrema over a type

Tiny wrapper around `Finset.sup'`, independent of a `Fintype` instance. Used
for finite nonempty envelopes/clauses of piecewise affine profiles. API as
for `iSup` / `iInf`, but the codomain need only be a semilattice.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {α ι : Type*}

/-- Supremum over a finite nonempty type. -/
@[to_dual /-- Infimum over a finite nonempty type. -/]
def finSup [SemilatticeSup α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty f

@[to_dual]
lemma finSup_eq_sup' [SemilatticeSup α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finSup f = Finset.univ.sup' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.sup' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)

section Semilattice

variable [SemilatticeSup α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

@[to_dual (attr := simp) le_finInf_iff]
lemma finSup_le_iff : finSup f ≤ a ↔ ∀ i, f i ≤ a := by
  let := Fintype.ofFinite ι
  simp [finSup_eq_sup']

@[to_dual le_finInf]
lemma finSup_le (h : ∀ i, f i ≤ a) : finSup f ≤ a := finSup_le_iff.mpr h

@[to_dual finInf_le]
lemma le_finSup (f : ι → α) (i : ι) : f i ≤ finSup f :=
  finSup_le_iff.mp le_rfl i

@[to_dual finInf_le_of_le]
lemma le_finSup_of_le (i : ι) (h : a ≤ f i) : a ≤ finSup f :=
  h.trans (le_finSup f i)

@[to_dual (attr := gcongr)]
lemma finSup_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finSup f ≤ finSup g :=
  finSup_le fun i => le_finSup_of_le i (h i)

@[to_dual (attr := simp)]
lemma finSup_const (a : α) : (finSup fun _ : ι => a) = a :=
  le_antisymm (finSup_le fun _ => le_rfl) (le_finSup (fun _ => a) (Classical.arbitrary ι))

@[to_dual]
lemma finSup_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊔ b)) (hf : ∀ i, P (f i)) : P (finSup f) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup']
  exact Finset.sup'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)

@[to_dual]
lemma apply_finSup {β : Type*} [SemilatticeSup β]
    (g : α → β) (hg : ∀ a b, g (a ⊔ b) = g a ⊔ g b) :
    g (finSup f) = finSup (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup', finSup_eq_sup']
  exact Finset.apply_sup'_eq_sup'_comp _ _ hg

@[to_dual]
lemma finSup_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finSup f = finSup g := by
  apply eq_of_forall_ge_iff
  intro a
  rw [finSup_le_iff, finSup_le_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩

end Semilattice

section LinearOrder

variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}

@[to_dual]
lemma exists_eq_finSup (f : ι → α) : ∃ i, f i = finSup f :=
  finSup_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (sup_of_le_right h).symm ▸ hb)
      (fun h => (sup_of_le_left h).symm ▸ ha))
    (fun i => ⟨i, rfl⟩)

@[to_dual finInf_le_iff]
lemma le_finSup_iff : a ≤ finSup f ↔ ∃ i, a ≤ f i := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finSup f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_finSup_of_le i hi

@[to_dual finInf_lt_iff]
lemma lt_finSup_iff : a < finSup f ↔ ∃ i, a < f i := by
  rw [← not_le, finSup_le_iff]
  simp only [not_forall, not_le]

@[to_dual lt_finInf_iff]
lemma finSup_lt_iff : finSup f < a ↔ ∀ i, f i < a := by
  rw [← not_le, le_finSup_iff]
  simp only [not_exists, not_le]

@[to_dual]
lemma monotone_finSup {β : Type*} [SemilatticeSup β] {g : α → β}
    (hg : Monotone g) : g (finSup f) = finSup (fun i => g (f i)) :=
  apply_finSup g hg.map_sup

end LinearOrder

open OAI.NumberTheory.Transcendence.Tensor
variable [Finite ι] [Nonempty ι]

@[simp] theorem PL.finSup_apply (f : ι → PL) (x : Plane) :
    finSup f x = finSup (fun i => f i x) :=
  apply_finSup (fun g : PL => g x) (fun _ _ => rfl)

@[simp] theorem PL.finInf_apply (f : ι → PL) (x : Plane) :
    finInf f x = finInf (fun i => f i x) :=
  apply_finInf (fun g : PL => g x) (fun _ _ => rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Masks for symmetric-algebra pressures

Masks are auxiliary independent rows with taps. When applied
to a signal they provide a decomposition into shares (each a polynomial),
tapped according to the respective clause profiles.

Here are bare masks and their profile calculus, independent of the signal.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A mask. Each clause is a finite nonempty maximum of affine facets.
There is one **head clause** and a (possibly empty) family of
**side clauses** indexed by the row type `Y`.

Each side clause has a distinguished facet, the row's own pair, with
strictly maximal intercept. The head clause starts strictly below
every side clause at the origin. Facets need not be essential.

When applied to a signal the mask introduces one fresh row per side clause.
Every facet (except the distinguished ones) represents a tap. The
signal tapped by a side clause is the corresponding row variable;
the head clause taps the remaining difference. -/
structure Mask where
  /-- Row / side-clause index type. -/
  Y : Type
  /-- Head facet index type. -/
  I : Type
  /-- Side facet index types (other than the distinguished facet). -/
  J : Y → Type
  [fintypeY : Fintype Y]
  [finiteI : Finite I]
  [finiteJ : ∀ y, Finite (J y)]
  [nonemptyI : Nonempty I]
  row : Y → Pair
  head : I → Pair
  side : ∀ y, J y → Pair
  head_lt : ∀ i y, (head i).b < (row y).b
  side_lt : ∀ y j, (side y j).b < (row y).b

attribute [instance] Mask.fintypeY Mask.finiteI Mask.finiteJ Mask.nonemptyI

namespace Mask

variable (M : Mask)


/-- All side clause facets, including the row's own pair. -/
def sideFacet (y : M.Y) : Option (M.J y) → Pair :=
  fun i => i.elim (M.row y) (M.side y)

@[simp] lemma sideFacet_none (y : M.Y) :
    M.sideFacet y none = M.row y := rfl

@[simp] lemma sideFacet_some (y : M.Y) (j : M.J y) :
    M.sideFacet y (some j) = M.side y j := rfl

/-- Head clause profile. -/
def headProfile : PL := finSup fun i => (M.head i).pl

/-- Side clause profile. -/
def sideProfile (y : M.Y) : PL := finSup fun j => (M.sideFacet y j).pl

/-- All clause profiles. -/
def clause : Option M.Y → PL :=
  fun i => i.elim M.headProfile M.sideProfile

@[simp] lemma clause_none : M.clause none = M.headProfile := rfl

@[simp] lemma clause_some (y : M.Y) :
    M.clause (some y) = M.sideProfile y := rfl

/-- Mask profile (minimum over clauses). -/
def profile : PL := finInf M.clause

lemma profile_le_head : M.profile ≤ M.headProfile :=
  finInf_le M.clause none

lemma head_le (i : M.I) : (M.head i).pl ≤ M.headProfile :=
  le_finSup (fun i => (M.head i).pl) i

lemma row_le (y : M.Y) : (M.row y).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) none

lemma headProfile_lt (y : M.Y) :
    M.headProfile 0 < (M.row y).b := by
  rw [headProfile, PL.finSup_apply, finSup_lt_iff]
  intro i
  simpa using M.head_lt i y

@[simp] lemma sideProfile_zero (y : M.Y) :
    M.sideProfile y 0 = (M.row y).b := by
  apply le_antisymm
  · rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_ | j)
    · simp
    · simpa using (M.side_lt y j).le
  · simpa using M.row_le y 0

@[simp] lemma profile_zero :
    M.profile 0 = M.headProfile 0 := by
  apply le_antisymm (M.profile_le_head 0)
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_ | y)
  · exact le_rfl
  · simpa using (M.headProfile_lt y).le

/-- Dummy mask integrand, independent of the signal/model/field. -/
def dummyProfile : PL :=
  M.headProfile - M.profile + ∑ y, (M.sideProfile y - (M.row y).pl)

/-- New tap indices of the mask. -/
abbrev Tap := M.I ⊕ (Σ y : M.Y, M.J y)

/-- Their pairs. -/
def tapLoc : M.Tap → Pair :=
  Sum.elim M.head fun p => M.side p.1 p.2

/-- Add the same constant to every intercept of the mask. -/
abbrev shift (c : ℝ) : Mask :=
  { M with
    row y := M.row y + ⟨0, c⟩
    head i := M.head i + ⟨0, c⟩
    side y j := M.side y j + ⟨0, c⟩
    head_lt i y := by simpa using M.head_lt i y
    side_lt y j := by simpa using M.side_lt y j }

/-- Scale all locations and intercepts by the same positive scalar. -/
abbrev scale (r : ℝ) (hr : 0 < r) : Mask :=
  { M with
    row y := r • M.row y
    head i := r • M.head i
    side y j := r • M.side y j
    head_lt i y := by simpa using mul_lt_mul_of_pos_left (M.head_lt i y) hr
    side_lt y j := by simpa using mul_lt_mul_of_pos_left (M.side_lt y j) hr }

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Cap
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capping a mask with another clause

This adds the third clause for the independent signal (catalyst).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)

/-- Include the affine clause `a`. -/
def cap (ha : M.profile 0 < a.b) : Mask where
  Y := Option M.Y
  I := M.I
  J y := y.elim Empty M.J
  finiteJ
    | none => inferInstanceAs (Finite Empty)
    | some y => M.finiteJ y
  row y := y.elim a M.row
  head := M.head
  side
    | none => Empty.elim
    | some y => M.side y
  head_lt i
    | none => by
        have h : (M.head i).b ≤ M.profile 0 := by simpa using M.head_le i 0
        exact h.trans_lt ha
    | some y => M.head_lt i y
  side_lt
    | none => fun j => Empty.elim j
    | some y => M.side_lt y

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Tent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal sensor profiles

Chapter "Activation" defines two-clause *sensors*: the increasing branch is
tapped on the input minus a fresh row, and the decreasing branch on that row.
This file is the geometry/data for sensors. Both branches are finite maxima of
lines; often, outside the gain lemma, each is just one line.

We permit sensors with nonpositive peak and decreasing branch with nonpositive
intercept. Only essential strict conditions at horizontal coordinate 0: first
branch negative and strictly below second branch, and a unique prescribed
top line for the decreasing branch at 0. These conditions are preserved by
lowering both branches uniformly, even by amounts larger than the peak.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology

/-- Horizontal slope (= site x-coordinate) and intercept. -/
@[ext]
structure Line where
  a : ℝ
  b : ℝ

def Line.eval (l : Line) (x : ℝ) := l.a * x + l.b

instance instCoeFunLineForallReal : CoeFun Line (fun _ ↦ ℝ → ℝ) := ⟨Line.eval⟩

namespace Line

theorem apply (l : Line) (x : ℝ) : l x = l.a * x + l.b := rfl
@[simp] theorem mk_apply (a b x : ℝ) : (Line.mk a b) x = a * x + b := rfl
@[simp] theorem apply_zero (l : Line) : l 0 = l.b := by simp [apply]

@[fun_prop] theorem continuous (l : Line) : Continuous l := by
  exact (continuous_const.mul continuous_id).add continuous_const

@[simps] def lower (l : Line) (r : ℝ) : Line := ⟨l.a, l.b - r⟩

@[simp] theorem lower_apply (l : Line) (r x : ℝ) : l.lower r x = l x - r :=
  (add_sub_assoc ..).symm

@[simp] theorem lower_zero (l : Line) : l.lower 0 = l := by ext <;> simp

end Line

/-- Two clauses. The decreasing clause consists of a distinguished
line (`row`, dominant at zero) and the `side` lines. -/
structure Tent where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [ne : Nonempty I]
  head : I → Line
  row : Line
  side : J → Line
  head_pos : ∀ i, 0 < (head i).a
  row_neg : row.a < 0
  side_neg : ∀ j, (side j).a < 0
  head_neg : ∀ i, (head i).b < 0
  head_lt : ∀ i, (head i).b < row.b
  side_lt : ∀ j, (side j).b < row.b

attribute [instance] Tent.finI Tent.finJ Tent.ne

namespace Tent

variable (t : Tent) {x y : ℝ}

/-- Increasing branch -/
def f (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.head · x)

def branch : Option t.J → Line
  | none => t.row
  | some j => t.side j

/-- Decreasing branch -/
def g (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.branch · x)

/-- Mask/read profile -/
def W (x : ℝ) : ℝ := min (t.f x) (t.g x)

theorem f_lt : t.f x < y ↔ ∀ i, t.head i x < y := by simp [f]

@[fun_prop] theorem continuous_f : Continuous t.f :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

@[fun_prop] theorem continuous_g : Continuous t.g :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

@[fun_prop] theorem continuous_W : Continuous t.W := t.continuous_f.min t.continuous_g

theorem f_neg : t.f 0 < 0 := t.f_lt.mpr fun i ↦ by simpa using t.head_neg i

/-- A horizontal cutoff used in the archimedean penalty estimate. -/
def ValidCut (d : ℝ) : Prop := 0 < d ∧ t.f d ≤ 0 ∧ t.f d ≤ t.g d

/-- Two straight lines supplied as the increasing and decreasing branches. -/
def straight (u v : Line) (hu : 0 < u.a) (hv : v.a < 0)
    (hneg : u.b < 0) (hlt : u.b < v.b) : Tent where
  I := Unit
  J := Empty
  head _ := u
  row := v
  side := fun i ↦ i.elim
  head_pos _ := hu
  row_neg := hv
  side_neg := fun i ↦ i.elim
  head_neg _ := hneg
  head_lt _ := hlt
  side_lt := fun i ↦ i.elim

/-- Lower all intercepts by `r`, the increasing branch by an additional `p`
and the non-row taps in the decreasing branch by an additional `q`.
Negative inputs are clipped to zero separately. -/
def damp (r p q : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0 + max p 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0 + max q 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  head_lt i := by
    simp only [Line.lower_b]
    linarith only [(t.head_lt i), le_max_right p 0]
  side_lt j := by
    simp only [Line.lower_b]
    linarith only [(t.side_lt j), le_max_right q 0]

/-- Lower all intercepts by `r`, clipped below at zero. -/
def lower (r : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le (le_max_right _ _))
  head_lt i := sub_lt_sub_right (t.head_lt i) _
  side_lt j := sub_lt_sub_right (t.side_lt j) _

@[simp] theorem lower_zero : t.lower 0 = t := by simp [lower]

end Tent

/-- A finite family of sensors, the masks `tent` applied to the respective
signals `z` on labels `L`. -/
structure Sensors (R L : Type) where
  I : Type
  [fin : Fintype I]
  tent : I → Tent
  z : I → L → R

attribute [instance] Sensors.fin

namespace Sensors

variable {R R' L : Type} (S T : Sensors R L)

def empty : Sensors R L := ⟨Empty, Empty.elim, Empty.elim⟩

def append : Sensors R L where
  I := S.I ⊕ T.I
  tent := Sum.elim S.tent T.tent
  z := Sum.elim S.z T.z

instance instAppend : Append (Sensors R L) := ⟨append⟩

/-- Lower sensors individually, with negative inputs clipped to zero. -/
def lower (r : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).lower (r i)
  z := S.z

@[simp] theorem lower_zero : S.lower (fun _ => 0) = S := by simp [lower]

/-- See `Tent.damp`. -/
def damp (r p q : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).damp (r i) (p i) (q i)
  z := S.z

def map (f : R → R') : Sensors R' L where
  I := S.I
  tent := S.tent
  z i := f ∘ S.z i

/-- Family contains this sensor. -/
def Has (z : L → R) (t : Tent) : Prop := ∃ i, S.z i = z ∧ S.tent i = t

@[simp] theorem has (i : S.I) : S.Has (S.z i) (S.tent i) := ⟨i, rfl, rfl⟩

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Cover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extraction: sensor coverage hypotheses

An eventual version of the multiplicative fundamental-domain covering
condition in the Frobenius read lemma.
-/

section
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-- All sites (slopes) of the sensor lie on a bounded segment. -/
def Tent.Small (t : Tent) (C : ℝ) : Prop :=
  |t.row.a| ≤ C ∧ (∀ i, |(t.head i).a| ≤ C) ∧ (∀ j, |(t.side j).a| ≤ C)

namespace Sensors
variable {R L : Type}

/-- Every sufficiently large point on the positive axis is covered
by a Frobenius dilate of some sensor's good region.
Used for copying a signal mod the prime `q`. -/
def Covers (S : Sensors R L) (z : L → R) (q : ℕ) (v : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

/-- Like `Covers`, using only sensors with bounded sites.
Used for copying exact signals via an auxiliary prime. -/
def CoversSmall (S : Sensors R L) (z : L → R) (q : ℕ) (v C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ t.Small C ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

/-- Horizontal unit vector D. -/
def axis : Plane := !₂[1, 0]

@[simp] lemma axis_zero : axis 0 = 1 := rfl
@[simp] lemma axis_one : axis 1 = 0 := rfl

lemma plane_inner (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[simp] lemma axis_inner (x : Plane) : ⟪axis, x⟫ = x 0 := by simp [plane_inner]
@[simp] lemma inner_axis (x : Plane) : ⟪x, axis⟫ = x 0 := by simp [plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Mask
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sensor as mask -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

/-- Line as an affine facet on the plane. -/
def Line.pair (l : Line) : Pair := ⟨l.a • axis, l.b⟩

@[simp] lemma Line.pair_apply (l : Line) (P : Plane) : l.pair P = l (P 0) := by
  simp [pair, apply, real_inner_smul_left]

@[simp] lemma Line.pair_site (l : Line) : l.pair.site = l.a • axis := rfl
@[simp] lemma Line.pair_b (l : Line) : l.pair.b = l.b := rfl

namespace Tent

variable (t : Tent)

/-- Two-clause mask: increasing branch is the head clause,
decreasing branch the unique side clause. -/
abbrev mask : Mask where
  Y := Unit
  I := t.I
  J _ := t.J
  row _ := t.row.pair
  head i := (t.head i).pair
  side _ j := (t.side j).pair
  head_lt i _ := t.head_lt i
  side_lt _ j := t.side_lt j

@[simp] lemma mask_headProfile (P : Plane) :
    t.mask.headProfile P = t.f (P 0) := by
  simp [Mask.headProfile, mask, f, finSup_eq_sup']

lemma mask_neg : t.mask.profile 0 < 0 := by simpa using t.f_neg

end Tent

namespace Sensors

variable {R L : Type} (S : Sensors R L)

abbrev masks (i : S.I) : Mask := (S.tent i).mask

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

lemma cvx_zero : Cvx 0 := Pair.pl_zero ▸ (0 : Pair).cvx

lemma cvx_const (a) : (const a).Cvx := by
  convert (Pair.mk 0 a).cvx
  ext; simp

lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, (Finset.sup'_union hs ht _).symm⟩

lemma cvx_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Cvx) : (s.sup' hs f).Cvx :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf

/-- Generate convex PL by taking max of pairs. -/
@[elab_as_elim]
lemma Cvx.induction {motive : ∀ f : PL, f.Cvx → Prop} (hf : f.Cvx)
    (pair : ∀ p : Pair, motive p.pl p.cvx)
    (sup : ∀ f g hf hg, motive f hf → motive g hg → motive (f ⊔ g) (hf.sup hg)) :
    motive f hf := by
  obtain ⟨s, hs, rfl⟩ := hf
  have : ∃ h, motive (s.sup' hs Pair.pl) h := by
    apply Finset.sup'_induction hs _ (p := fun f => ∃ h, motive f h)
    · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩
      exact ⟨_, sup f g hf hg hf' hg'⟩
    · exact fun i _ => ⟨_, pair i⟩
  exact this.choose_spec

lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    induction hg using Cvx.induction with
    | pair q => rw [← Pair.pl_add]; exact Pair.cvx _
    | sup _ _ _ _ h k => rw [add_sup]; exact h.sup k
  | sup _ _ _ _ h k => rw [sup_add]; exact h.sup k

lemma Cvx.sub_pair (hf : f.Cvx) (p : Pair) : (f - p.pl).Cvx := by
  rw [sub_eq_add_neg, ← Pair.pl_neg]
  exact hf.add (Pair.cvx _)

/-- Add a convex function to make `f` convex. -/
lemma exists_cvx_add (f : PL) : ∃ g : PL, g.Cvx ∧ (f + g).Cvx := by
  have join {f g u v : PL} (hu : u.Cvx) (hv : v.Cvx) (hf : (f + u).Cvx) (hg : (g + v).Cvx) :
      ((f ⊔ g) + (u + v)).Cvx := by
    rw [sup_add, ← add_assoc f, add_comm u v, ← add_assoc g]
    exact (hf.add hv).sup (hg.add hu)
  induction f using PL.induction with
  | pair p => exact ⟨0, cvx_zero, by simpa using p.cvx⟩
  | sup _ _ h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    exact ⟨u + v, hu.add hv, join hu hv hf hg⟩
  | inf f g h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    refine ⟨(f ⊔ g) + (u + v), join hu hv hf hg, ?_⟩
    rw [← add_assoc, inf_add_sup, add_add_add_comm]
    exact hf.add hg

lemma exists_cvx_sub (f : PL) : ∃ g h : PL, g.Cvx ∧ h.Cvx ∧ f = g - h := by
  obtain ⟨g,hg,hf⟩ := f.exists_cvx_add
  exact ⟨_, _, hf, hg, (add_sub_cancel_right ..).symm⟩

/-- Finite minimum of convex functions. -/
lemma exists_inf'_cvx (f : PL) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨g,h,hg,hh,rfl⟩ := f.exists_cvx_sub
  obtain ⟨s,hs,rfl⟩ := hh
  refine ⟨s.image (fun p => g - p.pl), hs.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg.sub_pair p
  · rw [Finset.inf'_image, Function.id_comp]
    apply le_antisymm
    · refine Finset.le_inf' _ _ (fun p hp => sub_le_sub_left ?_ _)
      exact Finset.le_sup' _ hp
    · rw [le_sub_comm, Finset.sup'_le_iff]
      intro p hp
      rw [le_sub_comm]
      exact Finset.inf'_le (fun p => g - p.pl) hp

/-- Induction by convex generators and min. -/
@[elab_as_elim]
lemma inf_induction {motive : PL → Prop} (f : PL)
    (base : ∀ f : PL, f.Cvx → motive f)
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  obtain ⟨s, hs, h, rfl⟩ := f.exists_inf'_cvx
  exact Finset.inf'_induction _ _ (fun _ h _ k => inf _ _ h k) (fun _ hi => base _ (h _ hi))


lemma homog_zero : Homog 0 := fun _ _ _ => by simp

namespace Homog

lemma add (hf : f.Homog) (hg : g.Homog) : (f + g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_add]

lemma sup (hf : f.Homog) (hg : g.Homog) : (f ⊔ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_max_of_nonneg _ _ hc]

lemma inf (hf : f.Homog) (hg : g.Homog) : (f ⊓ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_min_of_nonneg _ _ hc]

lemma rescale_eq (hf : f.Homog) (ha : 0 < a) : f.rescale a = f := by
  ext
  simp only [rescale_apply, hf _ ha.le]
  field_simp

end Homog

/-! ### Recession -/

open Filter Topology

def IsRec (f g : PL) : Prop :=
  ∀ P, Tendsto (fun t => f.rescale t P) atTop (𝓝 (g P))

lemma Homog.isRec (hf : f.Homog) : IsRec f f := by
  intro P
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hf.rescale_eq ht]

lemma isRec_pair (p : Pair) : IsRec p.pl (Pair.mk p.site 0).pl := by
  intro P
  simp only [rescale_apply, Pair.pl_apply, Pair.apply_def,
    real_inner_smul_right]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := p.b) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id_eq]
  field_simp

lemma IsRec.sup {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊔ h) (g ⊔ k) := by
  intro P
  refine ((hf P).max (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, sup_apply, max_div_div_right ht]

lemma IsRec.inf {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊓ h) (g ⊓ k) := by
  intro P
  refine ((hf P).min (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, inf_apply, min_div_div_right ht]

lemma exists_isRec (f : PL) : ∃ g, IsRec f g := by
  induction f using PL.induction with
  | pair p => exact ⟨_, isRec_pair p⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.sup k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.inf k.choose_spec⟩

/-- Linear-growth profile at infinity. -/
def recession (f : PL) : PL := f.exists_isRec.choose

lemma isRec_recession (f : PL) : IsRec f f.recession := f.exists_isRec.choose_spec

lemma IsRec.recession_eq (h : IsRec f g) : f.recession = g :=
  PL.ext fun P => tendsto_nhds_unique (f.isRec_recession P) (h P)

lemma Homog.recession_eq (hf : f.Homog) : f.recession = f := hf.isRec.recession_eq

lemma recession_pair (p : Pair) : p.pl.recession = (Pair.mk p.site 0).pl :=
  (isRec_pair p).recession_eq

lemma recession_sup (f g : PL) : (f ⊔ g).recession = f.recession ⊔ g.recession :=
  (f.isRec_recession.sup g.isRec_recession).recession_eq

lemma recession_inf (f g : PL) : (f ⊓ g).recession = f.recession ⊓ g.recession :=
  (f.isRec_recession.inf g.isRec_recession).recession_eq

/-- Recession preserves lattice operations. -/
def recessionLat : LatticeHom PL PL where
  toFun := recession
  map_sup' := recession_sup
  map_inf' := recession_inf

lemma recession_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.sup' hs f).recession = s.sup' hs (fun i => (f i).recession) :=
  map_finset_sup' recessionLat hs f

/-- Homogeneous specialization: finite max of linear pairs. -/
lemma Cvx.exists_lin (hf : f.Cvx) (hf' : f.Homog) :
    ∃ (s : Finset Plane) (hs : s.Nonempty), f = s.sup' hs (fun x => (Pair.mk x 0).pl) := by
  classical
  obtain ⟨s,hs,rfl⟩ := hf
  refine ⟨s.image Pair.site, hs.image _, ?_⟩
  rw [← hf'.recession_eq, recession_sup', Finset.sup'_image]
  simp only [recession_pair, Function.comp_def]

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Match
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching affine pairs

For finite sets of pairs `s` and `t`, Fourier--Motzkin elimination supplies a
finite set of matches in the convex hulls (`Pair.matching`). Any upper bound on
the matched evaluations at `X` can be realized as an upper bound for all
`p ∈ s`, `q ∈ t` on a common splitting `P + Q = X` of the momentum. We'll use it
both for exact infimal convolution and to recognize affine minorants of finite
maxima (needed to interpolate taps).
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Motzkin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Non-strict version of existence between two finite sets. -/
lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩

/-- Eliminate one slope. With the finite set fixed before the objective,
the inequality can be applied simultaneously for all parameters. -/
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)

lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]

end Motzkin

namespace Pair

/-- Finite matching theorem for pairs. -/
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]

variable {s : Finset Pair}

lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]

lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Conv
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace PL
variable {f g h k l : PL}

lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩

lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩

/-- Witness that `h` is the attained infimal convolution of `f` and `g`. -/
def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)

lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩

lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩

lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _

lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)

lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩

lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩

lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm


lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)

lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩

lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)

lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc

lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]

namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc

lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _

lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _

lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff

end FiniteConv

lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))

lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩

lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']

lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)

lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq

lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Apply
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying masks

Adding one mask or a finite family to a Bose system. When adding
a family, the inputs of the masks must all be signals of the original
system (hence no input depends on the new rows of another mask).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X α : Type} [CommRing R]

namespace Mask

variable (M : Mask)

/-- The summands of a masked decomposition, in any ambient system. Here
`j` specifies the row indices of the mask. -/
def share (j : M.Y → X) (z : Signal R L X) :
    Option M.Y → Signal R L X :=
  fun c => c.elim (z - ∑ y, Signal.var (j y)) (fun y => Signal.var (j y))

@[simp]
lemma share_none (j : M.Y → X) (z : Signal R L X) :
    M.share j z none = z - ∑ y, Signal.var (j y) := rfl

@[simp]
lemma share_some (j : M.Y → X) (z : Signal R L X) (y : M.Y) :
    M.share j z (some y) = Signal.var (j y) := rfl

/-- Signals of the new taps. -/
def tapSig (j : M.Y → X) (z : Signal R L X) :
    M.Tap → Signal R L X :=
  Sum.elim (fun _ => M.share j z none) (fun p => Signal.var (j p.1))

end Mask

namespace Bose

variable (T : Bose R L X)

/-- Apply one mask to `z`, adding new rows and taps. -/
def mask (M : Mask) (z : Signal R L X) : Bose R L (X ⊕ M.Y) :=
  (T.addRows M.row).addTaps M.tapLoc
    (M.tapSig Sum.inr (Signal.rename Sum.inl z))

/-- Apply a family of masks in parallel, adding new rows and taps. -/
def masks [Finite α] (M : α → Mask) (z : α → Signal R L X) :
    Bose R L (X ⊕ (Σ i, (M i).Y)) :=
  (T.addRows (fun y => (M y.1).row y.2)).addTaps
    (fun t : Σ i, (M i).Tap => (M t.1).tapLoc t.2)
    (fun t => (M t.1).tapSig (fun y => Sum.inr ⟨t.1, y⟩) (Signal.rename Sum.inl (z t.1)) t.2)

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Tent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a capped tent on an independent label

Given a small sensor on `w`, the shared index `c` available over its
sites by convexity of taps, and a copy of `z + c*w` at the cap site,
we obtain a read of `z` with the capped profile. We multiply by `c`
facetwise, **not** invoking any multiplicative closure assumption
on reads.
-/

open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R] {T : Bose R L X}

namespace Activation.Tent

/-- The catalyst mask: cap the tent with one affine clause. -/
@[expose] def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg

end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bose measure

Measure used for integrating profiles in the Bose pressure formula.
See the manuscript §8, in particular the section "The Bose measure".
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

/-- We use a 3D radial density whose projection onto a coordinate axis agrees
with the target marginal density `g : x ↦ 1 / (4 t² sinh²(x/(2t)))`. Specifically
`kernel t r = -g'(r)/(2πr)` for `r > 0`, `t > 0`. -/
@[expose] def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)

/-- Associated density for projection onto the plane (integrate out last coordinate). -/
@[expose] def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))

end BoseMeasure

/-- Bose integration measure at scale `t > 0`. This is `νₜ` in the manuscript,
in particular `bose 1` corresponds to `ν`. Defined to be zero for nonpositive scales. -/
def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0

theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  ite_eq_left ht

theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  ite_eq_right ht.not_gt

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalized pressure of a mask family
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Cost of applying the mask to zero; independent of the price.
Defined by the Bose formula in profile form. -/
def Mask.dummy (M : Mask) (t : ℝ) : ℝ :=
  ∫ x, M.dummyProfile x ∂bose t

namespace Bose

variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]

/-- Normalized pressure of a mask family (including the base system).
Subtract exactly the dummy terms as for independent masks, retaining
the full base pressure. -/
def normPress [Finite α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X)
    (w : BoseWeight K L X := 1) : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
    (↑(∑ᶠ i, (M i).dummy t) : EReal)

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_MaskPrice_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalized pressure over centered labels

For applications of the mask bounds to classical data (sensors, probes).
The input of each mask is a genuine signal on labels; all rows are those
introduced by the masks themselves.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L α : Type} [CommRing R] [Field K] [Finite α]

/-- Bose system applying a family of masks to genuine signals.
The base classical data is `V` (always with implicit centering). -/
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))

/-- Pressure less dummy costs (including base). A real number when labels
are nonempty, scale positive, and all masks have profile negative at zero;
otherwise may use the dummy value `0` from `EReal.toReal`. -/
def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Shift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row translation

Operations on signals and weights.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R]

namespace Signal

/-- Translating the `Y` block of rows by signals independent of them. -/
def shiftVar (z : Y → Signal R L X) : X ⊕ Y → Signal R L (X ⊕ Y) :=
  Sum.elim (fun x => var (.inl x)) (fun y => var (.inr y) + rename Sum.inl (z y))

/-- Action of a row translation on polynomials. -/
def shift (z : Y → Signal R L X) :
    Signal R L (X ⊕ Y) →ₐ[R] Signal R L (X ⊕ Y) :=
  AlgHom.pi fun l =>
    (MvPolynomial.aeval (fun i => shiftVar z i l)).comp (Pi.evalAlgHom R _ l)

end Signal

/-- Apply a row translation to all taps of a system. -/
def Bose.shift (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  { T with tap := fun i => Signal.shift z (T.tap i) }

/-- Apply a row translation to a series. We will only use this when
all the shifts have zero constant coefficient; formal substitution
then converges. -/
def BoseWeight.shift (z : Y → Signal R L X) (w : BoseWeight R L (X ⊕ Y)) :
    BoseWeight R L (X ⊕ Y) :=
  fun l => MvPowerSeries.subst
    (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Law
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The sector calculus
## API

The heavier results are packaged in `Graded.Law` to separate proof dependencies.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K : Type}

/-- Split degrees into two independent factors. -/
def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)

/-- Tensor product of graded arrays. -/
def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2

variable [Field K] {v : AbsoluteValue K ℝ}

/-- API for a fixed price. -/
structure Laws (p : PlanePrice v) : Prop where
  /-- Additivity under tensor products, including the extended-value cases. -/
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p

  /-- No degree legs: pressure is ordinary price. -/
  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)

  /-- Change label type and degree presentation. -/
  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p

  /-- Weaken holdings. -/
  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p

  /-- Discard all but the low-weight face. -/
  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p

  /-- Diagonal maps on the degree legs of the source, and reindex target degrees.
  The valuation cost is compared on individual entries of the diagonal. -/
  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η

  /-- Coefficient kernel comparison. `U` gives a product of local matrices over
  an auxiliary ring of integral coefficients. The label is preserved.
  Only finitely many source degrees contribute for each label and target degree.
  Scores are compared for non-vanishing contributions only. -/
  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /-- More general kernel comparison: change labels along a local map (`f`) and
  produce an additional copy. Contributing degrees need only be finite for each
  source label, target degree and copy index. -/
  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /-- Joint convexity in placements of degree legs and in scores. -/
  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p

  /-- Translation invariance, all degree legs (use with trivial label set). -/
  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p

  /-- Exact one-row one-tap wire pressure. -/
  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)

/-- Sector calculus. -/
class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Law
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bose pressure laws

An interface to the pressure properties used downstream. See
the proof modules for derivation.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

/-- Laws at a fixed pricing and scale. -/
structure LawAt {R K : Type} [CommRing R] [Field K] (P : Pricing R K) (t : ℝ) : Prop where
  /-- Pressure with no rows and no taps is ordinary label cost. -/
  press_empty {L : Type} [Finite L] [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V)
  /-- Invariance under bijective relabeling. -/
  press_comap {L L' X : Type} [Finite L] [Finite L'] [Finite X]
      (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w
  /-- Additivity on independent products. -/
  press_prod {L L' X Y : Type} [Finite L] [Finite L'] [Finite X] [Finite Y]
      (T : Bose R L X) (U : Bose R L' Y) (w : BoseWeight K L X) (u : BoseWeight K L' Y) :
    (T.prod U).press P t (BoseWeight.prod w u) = T.press P t w + U.press P t u
  /-- Rows alone confer no cost. -/
  press_addRows {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L X) (r : Y → Pair) (w : BoseWeight K L X) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w
  /-- Tap monotonicity. In particular a derivable tap can be added for free,
  with no assumptions on the weight. Also records placement-reindexing
  invariance as a special case. -/
  press_mono {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f)
      (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w)
  /-- Convexity in leg positions and intercepts. -/
  press_convex {L X : Type} [Finite L] [Finite X]
      (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
      (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w
  /-- Row substitution bound in the case of topologically nilpotent shifts. -/
  shift_le {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
      (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
      (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
      (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w
  /-- Model pressure is unchanged by translating every pair. -/
  model_translate {X I : Type} [Fintype X] [Finite I]
      (r : X → Pair) (a : I → Pair) (A : I → X → R) (s : Pair) :
    (model (fun x => r x + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t
  /-- Affine taps bounded below by their linear parts. -/
  affine_lower {L X Y I : Type} [Finite L] [Finite X] [Fintype Y] [Finite I]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
      (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w)
  /-- Universal increment for adding linear taps to a model. When the model's
  input rows and old taps are available in a system, the model upper bounds
  the system's increase in pressure from adding the same new taps. -/
  increment {L X Y I J : Type} [Finite L] [Finite X] [Fintype Y] [Finite I] [Finite J]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
      (A : I → Y → R) (B : J → Y → R)
      (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
      (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
      (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t
  /-- One-row, one-tap formula. -/
  wire (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ)

/-- Sector calculus and Bose tap laws. -/
class Law : Prop extends Graded.Law where
  at_scale {R K : Type} [CommRing R] [Field K] (P : Pricing R K) {t : ℝ} (ht : 0 < t) :
    LawAt P t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Reindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reordering mask applications

Equalities on pressure including in the presence of a weight,
using the Yoneda trick and the universal property of mask application.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

/-- Swap the last two summands of a three-fold sum. -/
@[expose] def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Affine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translating and scaling masks
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask)

/-!
We prove formulas for profiles pointwise to reuse monotonicity.
-/

@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Hyperbolic
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scalar calculations for Bose density
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Filter Set
open scoped Topology

/-- Projected density. -/
@[expose] def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)

/-- Mass above a projection threshold (positive). -/
@[expose] def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t

/-- Expected hinge at threshold. -/
@[expose] def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))

variable {t x : ℝ}

theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity

theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp <;> positivity)).neg using 1
  all_goals try with_reducible_and_instances rfl
  unfold kernel
  field_simp
  ring

theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  all_goals try with_reducible_and_instances rfl
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring

theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity

theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  all_goals try with_reducible_and_instances rfl
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp

theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))

theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t

theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Projection
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unit projections and hinge integrals
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {t a x : ℝ}

theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp

theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl

@[local fun_prop] theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop

theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) (by fun_prop),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    all_goals try with_reducible_and_instances rfl
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))

variable {u : Plane}

theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl

theorem measurable_density (t) : Measurable (density t) := by
  unfold density
  fun_prop

/-- Unit projection has density `axis`. -/
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x) (by fun_prop)).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  rw [lintegral_mul_const _ (by fun_prop), lintegral_kernel ht hx]

theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity

theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)

theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']

theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Hinge
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hinge sums and Bose integrability

For a hinge `P ↦ (p P)⁺` vanishing near zero (`p.b < 0`),
`integral_pair_bose` gives the explicit Bose integral (hinge formula).
Finite sums of such hinges are likewise integrable, and can serve as
majorants for other functions of linear growth vanishing near zero.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

section

variable {p : Pair} {t : ℝ}

/-- A hinge with negative intercept is integrable for the Bose measure. -/
theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)

/-- The sum of hinges for a list. -/
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum

@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]

@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]

@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]

namespace BoseMeasure

/-- A finite sum of hinges with negative intercepts. -/
inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)

namespace IsSum

variable {f : PL}

theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    all_goals try with_reducible_and_instances rfl
    ext P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh

theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh

end IsSum

/-! ### Four-hinge buffer -/

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Four hinges in coordinate directions at threshold `a`. -/
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk (e i) (-a)).pl⁺ + (Pair.mk (-e i) (-a)).pl⁺)

end BoseMeasure

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

/-- Fixed barred limit: an ultrafilter on `t` tending to infinity. -/
abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)

namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

/-- Total dummy subtraction. -/
def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

/-- System applying the sensors to their inputs. -/
abbrev bose := V.maskBose S.masks S.z

variable [Finite L] [Field A] (P : Pricing R A)

/-- Normalized pressure: after dummy subtraction; still includes
the base price of the centered label tensor. -/
def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z

/-- Barred normalized pressure (same convention). -/
def bar : ℝ := limUnder barFilter (S.price V P)

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Amplify
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared-index amplification estimate

Work at finite scale. For the desired copy, combine each original system
with a catalyst, then take powers. These are the target labels. The source
labels also have an auxiliary interpolation index (one across the whole
power).

* Source classical information: add copies of the interpolation index
  at the desired site and extremes of the small range, and copy the
  masked output vector (the values `z' = z + c*w`) at the desired site.
* Source masks: then supply the catalyst masks too at no extra cost.
* Decode the target information via interpolation.
* Apply additivity.
-/

open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R K L : Type} [CommRing R] [Field K]

/-- A single proposed copy: the system, box data and signal,
site to copy to, bound on relevant sensor sites. -/
structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ

namespace Lane

variable (r : Lane R L)

variable (P : Pricing R K) (t : ℝ)

section

/-- Sensors relevant for recovering the copy, used to define the catalyst. -/
abbrev Relevant :=
  {i : r.S.I // r.S.z i = (fun l => (r.w l : R)) ∧ (r.S.tent i).Small r.d}

def catalyst (i : r.Relevant) := (r.S.tent i).catalyst r.s

/-- Price of the independent catalyst system. -/
def catalystPrice :=
  P.maskPrice t ⊥ r.catalyst (fun _ (z : r.b.Z) => (z : R))

end

/-! ### Labels -/

/-! ### Masks and prices at the stages of the construction -/

end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Reduction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residue cost comparison assumption

Used in extraction for both digit copies and the auxiliary prime.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- Integral tensors do not get more expensive under reduction.
In particular the pressure of the catalyst system in characteristic zero
can be bounded below after reduction. -/
@[expose] def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_FrobRead_Cover
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius coverage

The coverage condition needed for the Frobenius read extraction (`r:frobread`).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace

/-- Every momentum beyond a cutoff, after contraction by some power of
the prime, belongs to the region where a read at profile `f` suffices for
an output at site `v`. -/
@[expose] def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
  ∀ P, A < ⟪v, P⟫_ℝ →
    ∃ n : ℕ, ⟪v, ((q : ℝ) ^ n)⁻¹ • P⟫_ℝ ≤ f (((q : ℝ) ^ n)⁻¹ • P)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Residue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residue extraction costs

Combine reads at a collection of masks and use Frobenius after reduction.
-/

open OAI.NumberTheory.Transcendence.Tensor Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R L α K : Type} [CommRing R] [Finite α] [Field K]

/-- Mask profiles at a label signal cover all sufficiently large
horizontal momenta up to contraction by a power. -/
@[expose] def Reach {R L α : Type} (q : ℕ) (v : ℝ)
    (M : α → Mask) (x : α → L → R) (z : L → R) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (i : α), x i = z ∧
    ∀ p : Plane, p 0 = s / q ^ n → v * p 0 ≤ (M i).profile p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Local
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient ring for local tag certificates

At a finite place we can construct certificates over the valuation ring in
the number field itself. (In particular we can use the same thermal fields
as in product-formula variations; no completion morphisms needed.) Package
a few corollaries of the place API in these terms.
-/

noncomputable section

open NumberField IsLocalRing WithZero

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Valuation ring at a finite place. -/
abbrev whole : ValuationSubring K := (v.valuation K).valuationSubring

lemma abv_whole_le_one (x : v.whole) : v.abv (x : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr x.property

/-- Inclusion of global integers into the coefficient ring. -/
def toWhole : 𝓞 K →+* v.whole :=
  (algebraMap (𝓞 K) K).codRestrict _ fun x => v.valuation_le_one x

@[simp] lemma coe_toWhole (x : 𝓞 K) : (v.toWhole x : K) = x := rfl

end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sample
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluating pressures with the arithmetic prices

At global and local integral coefficients. The evaluation field is a common
extension of the number field (eventually, an algebraic closure), holding
all the roots needed in tag comparisons.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence.Arith

variable {A K : Type} [Field A] [Field K] [NumberField K]

/-- Cold evaluation on global integers. -/
def global (H : ColdPrice A) (i : K →+* A) : Pricing (𝓞 K) A :=
  H.pricing.comp (i.comp (algebraMap (𝓞 K) K))

variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

/-- Sample evaluation on local integers. -/
def Sample.atWhole (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing v.whole A where
  v := p.av
  price := p.price
  map := i.comp v.whole.subtype
  integral x := by
    rw [RingHom.comp_apply, p.av_map]
    exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_whole_le_one x) ht

/-- Sample evaluation on global integers. -/
def Sample.pricing (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing (𝓞 K) A :=
  (p.atWhole ht).comp v.toWhole

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Momentum space and virtual spectral algebras

Definitions corresponding to §"The local algebraic test" (r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

/-- Embedding by all real linear coordinates into the product of extended real lines. -/
def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫

/-- Momentum space `𝓜`: the closure of planar momenta, retaining all linear coordinates. -/
def Momentum : Type := ↥(closure (range evalMomentum))

namespace Momentum

instance instTopologicalSpace : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))

/-- View a planar point in momentum space. -/
def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩

instance instZero : Zero Momentum := ⟨of 0⟩

/-- Extended real coordinate: pairing with a site `u`. -/
def coord (P : Momentum) : Plane → EReal := P.1

/-- Horizontal coordinate. -/
abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)

/-- Closed addition relation (allows even opposite infinities on a coordinate). -/
def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))

end Momentum

/-- Virtual spectral algebra for a tag cutoff `m`. The unital algebra map
`(E → k) →ₐ[k] A` from label functions should be supplied separately.

Index convention: spectrum at 0 is empty; for tags beyond `m` we repeat
the spectrum at `m`. The product axiom is phrased for *failure* (membership
in the spectrum at index `i`). Then one must have a splitting with numbers
`a b < i` bounding the highest passed tags of the factors, and with their sum
also less than `i` except when both momenta are zero. -/
structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  /-- Spectrum at a tag: where passing fails. -/
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  /-- Contrapositive product rule. -/
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  /-- Spectral splitting across an affine cut. Also allows `u=0` (trivial splitting). -/
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})

namespace SpectralAlgebra

attribute [instance] ring algebra

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

instance instCoeSortType : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩

/-- Passing a tag. -/
def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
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

/-- Closure of the `Has` relation under local computation and convexity. -/
inductive Holds (V : View Plane E) : Plane → {X : Type} → (E → X) → Prop
  | actual {s : Plane} {X : Type} {x : E → X} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {X Y Z : Type} {x : E → X} {y : E → Y} {z : E → Z}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {X : Type} {x : E → X}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x

variable {E' X Y Z : Type}

/-- Holding at each point. -/
def HoldsOn (V : View Plane E) (S : Set Plane) (x : E → X) : Prop :=
  ∀ s ∈ S, V.Holds s x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Data for testing tags (apart from the scale parameters). -/
structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  /-- Reduction, possibly with automorphism. -/
  red : 𝓞 K →+* k
  /-- Map to the virtual algebra from label functions. -/
  φ : (E → k) →ₐ[k] A

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

/-- Interpret an integral signal in the virtual spectral algebra. -/
def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))

/-- First initial condition in a tag test (r:admissible). As for low holdings,
we allow the convex-deterministic closure of literal holdings. -/
def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P

variable {F : Type}

/-- Restrict a test from extended labels to base labels along a
projection. -/
def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))

@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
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

/-- Half arc length on the unit circle in the momentum plane. -/
def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

/-- A polytope in the plane containing the origin. -/
structure Cell where
  carrier : Set Plane
  zero_mem' : 0 ∈ carrier
  fg' : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = carrier

namespace Cell

instance instSetLikePlane : SetLike Cell Plane where
  coe := carrier
  coe_injective K L h := by cases K; cases L; congr

instance instPartialOrder : PartialOrder Cell := .ofSetLike _ _

variable (K L : Cell)

@[ext] lemma ext {K L : Cell} (h : ∀ x, x ∈ K ↔ x ∈ L) : K = L :=
  SetLike.ext h

@[simp] lemma zero_mem : 0 ∈ K := K.zero_mem'

lemma nonempty : (K : Set Plane).Nonempty := ⟨_, K.zero_mem⟩

lemma fg : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = K := K.fg'

lemma convex : Convex ℝ (K : Set Plane) := by
  obtain ⟨_, h⟩ := K.fg
  exact h ▸ convex_convexHull ..

lemma isCompact : IsCompact (K : Set Plane) := by
  obtain ⟨s, h⟩ := K.fg
  exact h ▸ s.finite_toSet.isCompact_convexHull ℝ

lemma isClosed : IsClosed (K : Set Plane) := K.isCompact.isClosed

/-! ### Vertices -/

lemma finite_extremePoints : ((K : Set Plane).extremePoints ℝ).Finite := by
  obtain ⟨s, h⟩ := K.fg
  rw [← h]
  exact s.finite_toSet.subset extremePoints_convexHull_subset

/-- Extreme points as a finite set. -/
def vertices : Finset Plane := K.finite_extremePoints.toFinset

lemma coe_vertices : (K.vertices : Set Plane) = (K : Set Plane).extremePoints ℝ :=
  Set.Finite.coe_toFinset _

lemma vertices_subset : (K.vertices : Set Plane) ⊆ K := by
  rw [K.coe_vertices]
  exact extremePoints_subset

lemma convexHull_vertices : convexHull ℝ (K.vertices : Set Plane) = K := by
  rw [K.coe_vertices, ← (K.finite_extremePoints.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints K.isCompact K.convex

lemma vertices_nonempty : K.vertices.Nonempty := by
  rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), K.convexHull_vertices]
  exact K.nonempty

lemma vertices_subset_iff {S : Set Plane} (hS : Convex ℝ S) :
    (K.vertices : Set Plane) ⊆ S ↔ (K : Set Plane) ⊆ S :=
  ⟨fun h => K.convexHull_vertices ▸ convexHull_min h hS, K.vertices_subset.trans⟩

/-! ### Radius -/

/-! ### Supremum and bottom -/

instance instZero : Zero Cell := ⟨⟨{0}, rfl, {0}, by simp⟩⟩

@[simp] lemma coe_zero : ((0 : Cell) : Set Plane) = {0} := rfl

@[simp] lemma mem_zero {x : Plane} : x ∈ (0 : Cell) ↔ x = 0 := Iff.rfl

lemma zero_le : 0 ≤ K := Set.singleton_subset_iff.mpr K.zero_mem

instance instOrderBot : OrderBot Cell where
  bot := 0
  bot_le := zero_le

instance instInhabited : Inhabited Cell := ⟨0⟩

@[simp] lemma bot_eq_zero : (⊥ : Cell) = 0 := rfl

lemma merge_vertices :
    convexHull ℝ ((K.vertices ∪ L.vertices : Finset Plane) : Set Plane) =
      convexHull ℝ ((K : Set Plane) ∪ L) := by
  rw [Finset.coe_union]
  conv_rhs => rw [← K.convexHull_vertices, ← L.convexHull_vertices]
  exact ((convexHull ℝ).closure_sup_closure ..).symm

instance instSemilatticeSup : SemilatticeSup Cell where
  sup K L := {
    carrier := convexHull ℝ ((K : Set Plane) ∪ L)
    zero_mem' := subset_convexHull _ _ (Or.inl K.zero_mem)
    fg' := ⟨_, merge_vertices K L⟩
  }
  le_sup_left _ _ _ h := subset_convexHull _ _ (Or.inl h)
  le_sup_right _ _ _ h := subset_convexHull _ _ (Or.inr h)
  sup_le _ _ M h h' := convexHull_min (Set.union_subset h h') M.convex

/-! ### Cells generated by finite sets -/

/-- The cell generated by a finite set. Always includes zero. -/
def hull (s : Finset Plane) : Cell where
  carrier := convexHull ℝ (insert 0 (s : Set Plane))
  zero_mem' := subset_convexHull _ _ (Set.mem_insert _ _)
  fg' := ⟨insert 0 s, by rw [Finset.coe_insert]⟩

lemma coe_hull (s : Finset Plane) :
    (hull s : Set Plane) = convexHull ℝ (insert 0 (s : Set Plane)) := rfl

lemma mem_hull {s : Finset Plane} {x} (hx : x ∈ s) : x ∈ hull s :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hx)

/-- Segment from 0 to x. -/
def seg (x : Plane) : Cell := hull {x}

@[simp] lemma mem_seg (x : Plane) : x ∈ seg x := mem_hull (Finset.mem_singleton_self _)

@[simp] lemma hull_singleton (x : Plane) : hull {x} = seg x := rfl

/-! ### Minkowski sum and dilation -/

lemma sum_vertices :
    convexHull ℝ ((K.vertices + L.vertices : Finset Plane) : Set Plane) =
      (K : Set Plane) + L := by
  rw [Finset.coe_add, convexHull_add, convexHull_vertices, convexHull_vertices]

instance instAdd : Add Cell where
  add K L := {
    carrier := (K : Set Plane) + L
    zero_mem' := by simpa using Set.add_mem_add (s := (K : Set Plane)) (t := L) K.zero_mem L.zero_mem
    fg' := ⟨_, sum_vertices K L⟩
  }

instance instAddCommMonoid : AddCommMonoid Cell where
  nsmul := nsmulRec
  zero_add K := SetLike.ext' (zero_add (K : Set Plane))
  add_zero K := SetLike.ext' (add_zero (K : Set Plane))
  add_assoc K L M := SetLike.ext' (add_assoc (K : Set Plane) L M)
  add_comm K L := SetLike.ext' (add_comm (K : Set Plane) L)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid Cell where
  add_le_add_left _ _ h _ := Set.add_subset_add_right h

lemma scaled_vertices (r : ℝ) :
    convexHull ℝ ((K.vertices.image (r • ·) : Finset Plane) : Set Plane) =
      r • (K : Set Plane) := by
  rw [Finset.coe_image]
  change convexHull ℝ (r • _) = _
  rw [convexHull_smul, convexHull_vertices]

instance instSMulReal : SMul ℝ Cell where
  smul r K := {
    carrier := r • (K : Set Plane)
    zero_mem' := ⟨0, K.zero_mem, smul_zero _⟩
    fg' := ⟨_, K.scaled_vertices r⟩
  }

instance instDistribMulActionReal : DistribMulAction ℝ Cell where
  one_smul K := SetLike.ext' (one_smul ℝ (K : Set Plane))
  mul_smul a b K := SetLike.ext' (mul_smul a b (K : Set Plane))
  smul_add a K L := SetLike.ext' (smul_add a (K : Set Plane) L)
  smul_zero a := SetLike.ext' (smul_zero a (A := Set Plane))

instance instSMulWithZeroReal : SMulWithZero ℝ Cell where
  zero_smul K := SetLike.ext' (Set.zero_smul_set K.nonempty)

instance instModuleNNReal : Module ℝ≥0 Cell where
  add_smul a b K := SetLike.ext' (K.convex.add_smul a.coe_nonneg b.coe_nonneg)
  zero_smul K := zero_smul ℝ K

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Cell
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supports and widths

`K.support` bundles the support function of a cell as a piecewise linear function.
Dual identity for intersections (inf-convolution) comes later.

`K.width` is defined from the Gaussian width of its vertices; in a later
module we express it via angular integration against half arc length.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

/-- Support function of a cell. -/
def support (K : Cell) : PL :=
  K.vertices.sup' K.vertices_nonempty fun x => (Pair.mk x 0).pl

/-- Width of a cell. -/
def width (K : Cell) : ℝ := Flat.width K.vertices

variable (K L : Cell)

lemma cvx_support : K.support.Cvx :=
  ⟨K.vertices.image (fun x => Pair.mk x 0), K.vertices_nonempty.image _, by
    rw [support, Finset.sup'_image]
    rfl⟩

lemma support_eq (P : Plane) :
    K.support P = K.vertices.sup' K.vertices_nonempty fun x => ⟪x, P⟫ := by
  simp [support]

lemma convex_half (P : Plane) (r : ℝ) : Convex ℝ {x | ⟪x, P⟫ ≤ r} := by
  simp_rw [real_inner_comm P]
  exact convex_halfSpace_le (innerSL ℝ P).toLinearMap.isLinear _

/-- The defining inequality for the support. -/
lemma support_le {P : Plane} {r : ℝ} :
    K.support P ≤ r ↔ ∀ x ∈ K, ⟪x, P⟫ ≤ r := by
  rw [support_eq, Finset.sup'_le_iff]
  exact K.vertices_subset_iff (convex_half ..)

lemma inner_le_support {x : Plane} (hx : x ∈ K) (P : Plane) :
    ⟪x, P⟫ ≤ K.support P :=
  K.support_le.mp le_rfl _ hx

lemma support_attained (P : Plane) : ∃ x ∈ K, K.support P = ⟪x, P⟫ := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun x => ⟪x, P⟫)
  exact ⟨x, K.vertices_subset hx, (K.support_eq _).trans h⟩

lemma support_nonneg : 0 ≤ K.support := by
  intro P
  change 0 ≤ _
  simpa using K.inner_le_support K.zero_mem P

lemma support_nonneg_apply (P : Plane) : 0 ≤ K.support P := K.support_nonneg P

/-- The support function determines the cell, by separation. -/
lemma mem_iff {x : Plane} : x ∈ K ↔ ∀ P, ⟪x, P⟫ ≤ K.support P := by
  refine ⟨fun h => K.inner_le_support h, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, c, hK, hx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  let P := (InnerProductSpace.toDual ℝ Plane).symm f
  obtain ⟨y, hy, hP⟩ := K.support_attained P
  have eq (z : Plane) : ⟪z, P⟫ = f z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  specialize h P
  rw [hP, eq, eq] at h
  exact (hx.trans_le h).not_gt (hK y hy)

@[simp] lemma support_zero : (0 : Cell).support = 0 := by
  apply le_antisymm _ (support_nonneg _)
  intro P
  change _ ≤ 0
  simp [support_le]

@[simp] lemma support_at_zero : K.support 0 = 0 := by
  apply le_antisymm _ (K.support_nonneg_apply _)
  simp [support_le]

@[simp] lemma support_add : (K + L).support = K.support + L.support := by
  ext P
  change _ = K.support P + L.support P
  refine le_antisymm ((support_le _).mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_support hx _) (L.inner_le_support hy _)
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    obtain ⟨y, hy, hy'⟩ := L.support_attained P
    rw [hx', hy', ← inner_add_left]
    exact (K + L).inner_le_support ⟨x, hx, y, hy, rfl⟩ _

lemma homog_support : K.support.Homog := by
  intro a ha P
  refine le_antisymm (K.support_le.mpr ?_) ?_
  · intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (K.inner_le_support hx _) ha
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    rw [hx', ← real_inner_smul_right]
    exact K.inner_le_support hx _

lemma support_hull_le (s : Finset Plane) {P : Plane} {r : ℝ} :
    (hull s).support P ≤ r ↔ 0 ≤ r ∧ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
  refine ⟨fun h => ⟨((hull s).support_nonneg_apply _).trans h,
    fun _ hx => ((hull s).inner_le_support (mem_hull hx) _).trans h⟩, ?_⟩
  rintro ⟨h0, h⟩
  rw [support_le]
  change (hull s : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ r}
  rw [coe_hull]
  exact convexHull_min (Set.insert_subset (by simpa using h0) h) (convex_half ..)

@[simp] lemma support_seg (x P : Plane) : (seg x).support P = max ⟪x, P⟫ 0 :=
  eq_of_forall_ge_iff fun _ => by rw [seg, support_hull_le, max_le_iff]; simp [and_comm]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bands

Finite unions of nondegenerate closed intervals in the positive reals, with a chosen
partition into intervals (allowed to touch at endpoints). These are used for the
regular bands of Definition a:regular and as frequency sets of low signals.
-/

section
noncomputable section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- A band, with its partition. -/
structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1

namespace Band

variable (B : Band)

/-- Underlying set, union of the closed intervals. -/
def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2

/-- Number of intervals in the partition. -/
def card : ℕ := B.intervals.card

/-- Length in log coordinates. -/
def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)

/-- The closed intervals cover all positive numbers up to dilation by powers of `r`. -/
def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier

/-- Fundamental band: covering + exact logarithmic length. -/
structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r

lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]

lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1

lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim

/-- Primes whose scaled value lies in the band. -/
def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset

/-- Total prime weight in band at scale `s`. -/
def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p

end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals of the finite comparison

* `Low Q E`: one low signal and its data (apart from the centered label tensor).
* `V.withLows lows`: add residue copies (`V` and such extensions are used as
  **centered** labels, as in `p.center`).
* `charge lows`: the nominal price increase.
* `LowOK V n lows M B`: holdings, angular budget per lane ≤ M, size bounds B.

Relative to "Height and angular budgets":

* We ask for polynomial (rather than QP) bounds, but only on the
  quantities needed.
* We use a weighted angular budget (twice destination depth, normalized
  here by the undoubled depth). This also suffices: on the set where
  the unweighted angular integral at e.g. factor 1.5 is charged,
  this weight dominates half the horizontal coordinate.
* We allow holding in the convex-deterministic closure.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

/-- Data of a low signal. -/
structure Low (Q : DigitPrime K) (E : Type) where
  /-- Signal itself, indexed by labels. -/
  x : E → 𝓞 K
  /-- Log width bound. -/
  h : ℝ
  /-- Holding polytope. -/
  cell : Cell
  /-- Frequency band. -/
  S : Band
  /-- Frequency lower bound. -/
  s : ℝ
  /-- Depth of destination (positive). -/
  v : ℝ
  h_nonneg : 0 ≤ h
  width (e : E) : WidthLE (x e) h
  fundamental : S.Fundamental Q.q
  s_pos : 0 < s
  s_le {f : ℝ} : f ∈ S.carrier → s ≤ f
  v_pos : 0 < v

variable {Q : DigitPrime K} {E ι : Type}

namespace Low

variable (a : Low Q E)

/-- Destination of residue copy. -/
def dest : Plane := a.v • axis

/-- Residue copied there. -/
def res : E → ZMod Q.q := Q.res ∘ a.x

/-- Charged cost for copying this residue. -/
def charge : ℝ :=
  (Real.log Q.q) * ∫ P : Plane, max (a.v * P 0 - a.cell.support P) 0 ∂angular

/-- Weighted angular budget term. -/
def budget : ℝ :=
  (1 + a.h) / a.s *
    ((∫ P : Plane, max (2 * a.v * P 0 - a.cell.support P) 0 ∂angular) / a.v)

/-- Pull back a low signal along a map on labels. -/
def comap {E' : Type} (f : E' → E) : Low Q E' :=
  { a with x := a.x ∘ f, width := fun e => a.width (f e) }

end Low

/-- View after low residue copies. -/
def View.withLows (V : View Plane E) [Finite ι] (lows : ι → Low Q E) : View Plane E :=
  V ⊔ View.join (fun i => View.copy (lows i).dest (lows i).res)

/-- Total low charge. -/
def charge [Fintype ι] (lows : ι → Low Q E) : ℝ :=
  ∑ i, (lows i).charge

/-- Bounds on the low signals in an `n`-lane configuration. -/
structure LowOK (V : View Plane E) (n : ℕ) [Fintype ι] (lows : ι → Low Q E)
    (M B : ℝ) : Prop where
  holds (i : ι) : V.center.HoldsOn (lows i).cell (lows i).x
  budget : ∑ i, (lows i).budget ≤ n * M
  card : Fintype.card ι ≤ n * B
  v_le (i : ι) : (lows i).v ≤ B
  inv_s_le (i : ι) : (lows i).s⁻¹ ≤ B
  card_S_le (i : ι) : (lows i).S.card ≤ B

namespace Low

variable (a : Low Q E) {E' : Type} (f : E' → E)

@[simp] lemma x_comap : (a.comap f).x = a.x ∘ f := rfl
@[simp] lemma h_comap : (a.comap f).h = a.h := rfl
@[simp] lemma cell_comap : (a.comap f).cell = a.cell := rfl
@[simp] lemma S_comap : (a.comap f).S = a.S := rfl
@[simp] lemma s_comap : (a.comap f).s = a.s := rfl
@[simp] lemma v_comap : (a.comap f).v = a.v := rfl
@[simp] lemma dest_comap : (a.comap f).dest = a.dest := rfl
@[simp] lemma res_comap : (a.comap f).res = a.res ∘ f := rfl
@[simp] lemma charge_comap : (a.comap f).charge = a.charge := rfl
@[simp] lemma budget_comap : (a.comap f).budget = a.budget := rfl

end Low

@[simp]
lemma charge_comap [Fintype ι] (lows : ι → Low Q E) {E' : Type} (f : E' → E) :
    charge (fun i => (lows i).comap f) = charge lows := rfl

namespace View

variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)

@[simp]
lemma rel_withLows (u : Plane) (x y : E) :
    (V.withLows lows).rel u x y ↔
      V.rel u x y ∧ (∀ i, u = (lows i).dest → (lows i).res x = (lows i).res y) :=
  Iff.rfl

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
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

/-- Prime scale. -/
def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100

/-- The fundamental band `L` and its trimmed core. -/
structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength

/-- The band of dilations `H`. The constant `c` is a fixed positive real. -/
structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1

/-- Prime excess persists throughout `H` for the given weight. -/
def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w

/-- Parameters held fixed in asymptotics, apart from field data and `q`. -/
structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c

/-- Regular data at one scale, without field data. -/
structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H

namespace Scale

/-- Asymptotic filter: `b` hence `m` and `X` tending to infinity.
Nontriviality need not be assumed; the prime excess lemma produces frequent excess at its
chosen parameters. -/
def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_TagTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Data of a tag test. -/
structure TagTest (Q : DigitPrime K) (s : Scale Q.q sa)
    {k : Type} [Field k] (A : SpectralAlgebra k s.m) (E : Type)
    extends CoreTest K A E where
  q_ne : (Q.q : k) ≠ 0
  l : ℝ
  mem : l ∈ s.core.carrier

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}

/-- Initial conditions. -/
structure TagTest.Good (t : TagTest Q s A E)
    (V : View Plane E) (lows : ι → Low Q E) : Prop where
  available : t.toCoreTest.Available V
  low (i : ι) {P : Momentum} {f : ℝ}
    (h : P.s = (f : EReal))
    (hmem : t.l * f ∈ (lows i).S.carrier)
    (hgap : ((3 / 4 : ℝ) : EReal) < P.coord (lows i).dest) :
    A.Pass 1 (t.eval (lows i).x) P

namespace TagTest

variable {F : Type}

/-- Restrict a test to base labels. -/
def project (t : TagTest Q s A E) (f : E → F) : TagTest Q s A F where
  toCoreTest := t.toCoreTest.project f
  q_ne := t.q_ne
  l := t.l
  mem := t.mem

@[simp] lemma project_l (t : TagTest Q s A E) (f : E → F) : (t.project f).l = t.l := rfl

@[simp] lemma project_toCoreTest (t : TagTest Q s A E) (f : E → F) :
    (t.project f).toCoreTest = t.toCoreTest.project f := rfl

end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Gain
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

/-- Final output site. -/
def finalSite : Plane := (1 / 100 : ℝ) • axis

/-- `T⁺` as a view. Add low residues, then outputs (combined as a tuple at
the final site). As always we use this as a centered label tensor. -/
def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)

/-- Admissibility for low signals indexed by `ι`, outputs in `n` lanes,
centered label view `V` on `E`. We always use finite nonempty `E`,
positive `n`, though not needed as parameters in the definition itself.
`C` is a size parameter, uniform across scales in final uses.

Following the paper:
* `b` takes the role of `m^ξ`.
* We specify a uniform error allowance of the form
  constant times `sqrt(log m)` in the output height. -/
structure Admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + C * Real.sqrt (Real.log s.m))
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P

/-- Excess price per lane, to be compared between two bounds. -/
def gain [Finite E] (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : ℝ :=
  (J.center (V.withFinal lows y) - H.center V - charge lows) / n

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extraction interface
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Recover low residues and exact outputs from sensors, in the sense of
a bound on the digit-characteristic price of the tensor with all the copies.

Uniformity: the large-`m` bound depends on field, log-width and site
constants and tolerance, not number of lanes, labels, lows, or the
auxiliary prime. Efficiency of the sensors is a separate matter.

Both primes are assumed to come with an appropriate residue price.
No Galois or splitting assumptions are used here. `z` can represent e.g.
the tuple of *already conjugated* outputs. -/
class Law : Prop where
  extract (K : Type) [Field K] [NumberField K]
    (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Bend
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bend with independently variable affine pieces

In the perturbation argument we need a very small convex PL addend (a "bend") on a given
interval. Each affine piece has a center, and can attain the maximum only close to its center.
The construction uses quadratic tangents on a net as in the manuscript.

Importantly we can perturb the intercepts independently while preserving these conditions.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- Finite family of affine functions used to bend a clause. The `main` one is intended to have
highest intercept. -/
structure Bend where
  I : Type
  [fin : Fintype I]
  center : I → ℝ
  slope : I → ℝ
  intercept : I → ℝ
  main : I

attribute [instance] Bend.fin

namespace Bend

variable (b : Bend)

instance instNonemptyI : Nonempty b.I := ⟨b.main⟩

def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)

/-- Properties to maintain under perturbations θ. -/
structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  center_mem (i) : b.center i ∈ Icc d u
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    |Real.log s - Real.log (b.center i)| ≤ ρ

/-- Actual bend value. -/
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s

end Bend

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Path
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cheap extensions by auxiliary masks

A `Bose.Path` adjoins masks one at a time, bounding their cumulative normalized
cost by a real number. This is how we record virtual programs, cf. "From spectral
cuts to finite certificates" and "Charging the finite places".

Here we take uniform integral bounds for all `t > 0`. The normalized cost bound
will work even if the base has been augmented by other masks in parallel.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L : Type} [CommRing R]

/-- Sequence of mask steps from `T` to `U`, including the old rows via `e`, with
cumulative normalized cost ≤ `ε`. -/
inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Window
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Window containing the peak region of a sensor
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-- Conditions ensuring the tent has strictly negative profile outside a window
and is strictly below a peak bound. Require room at the left endpoint to use
it as a cutoff (`Tent.ValidCut`) for this and neighboring tents. -/
structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s < peak

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Perturb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Perturbing a sensor to allow localized shifts of its profile

We add the same small bend to **both** branches of a sensor. The resulting profile has
independent parameters, each affecting it in a short horizontal interval.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/-- Family of sensors dominating `t` where positive; includes knobs (intercept perturbations)
each affecting a small horizontal region.

The `loss` condition controls the loss of profile in passing from one perturbation to
another by a loss in one knob whose center is close on the log scale. -/
structure Perturb (t : Tent) (d u peak ρ ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  center : I → ℝ
  center_mem (i) : center i ∈ Icc d u
  tent : (I → ℝ) → Tent
  region : Set (I → ℝ)
  region_mem : region ∈ 𝓝 0
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧ |Real.log s - Real.log (center i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)

attribute [instance] Perturb.fin Perturb.ne

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tag certificates

As in ERH "Frobenius and the pressure of a product", certificates record how
much a signal can be lowered in local pressure comparisons. The tags are natural
numbers. The counting bound on a tag is not built into the certificate, only
needed at the pressure theorem (`n ≤ p`). A certificate at a high tag, even
above `p`, can be used at any smaller tag.

We implement only the product rules for **constant profiles**, as needed in
"From spectral cuts to finite certificates". The two-sided product rule has positivity constraints
including zero constant term for one of the input signals; these will simplify
the formal series substitutions in the comparison. In the application, that input
is a row variable.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X : Type} [CommRing R]

/-- Tag certificate. -/
inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  /-- No gain. -/
  | bottom {x f} : Tag T p 0 x f
  /-- Actual read. -/
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  /-- Divisible by p. -/
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  /-- Frobenius congruence and actual read. -/
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  /-- One-sided product. -/
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  /-- Add tags by the paired-phase argument. -/
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_VTag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Virtual tags

A `VTag` is a certificate obtainable after some sequence of cheap mask steps.
It should remain obtainable even when starting at an arbitrary extended system;
this way we'll be able to concatenate the paths required for several certificates.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y : Type} [CommRing R]

/-- A tag for the signal on labels `z`, obtainable virtually with a profile satisfying
`req` (typically a lower bound on a specified region). -/
def VTag (T : Bose R L X) (p n : ℕ) (z : L → R) (req : PL → Prop) : Prop :=
  ∀ {Y : Type} [Finite Y] {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ (Z : Type) (V : Bose R L Z) (d : Y → Z),
        U.Path V d ε ∧ ∃ g, V.Tag p n (Signal.C z) g ∧ req g

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_Law
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor laws: statement

This file packages consequences of the mask estimates and product formula,
including the contribution of the archimedean places. We streamline the
argument of "Activation" (r:sectorbounds, r:arch, r:activation): the product
formula will be applied to pressure comparisons **with intercept penalties**
instead of charging sectors via explicit activation rates. The basic
intercepts to penalize on each sensor are:

* A common shift of all intercepts, by a cost of `h+R`, where `h` bounds
  log width at infinity, `R≥0` a tunable radius;
* A cost `exp(-R)` on just the head taps (on input minus row);
* Arbitrarily small cost on side taps.

The latter two are affordable via envelope and a valid cut `d` and account
for the term `4 exp(-R)/d` below. For the *new* sensors, we keep the common
shift in the comparison statement, as their `h+R` will ultimately be
canceled with tag gain. For the *old* sensors, the `Charged` predicate will
let us work at the original intercepts.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

/-- `U` accounts for archimedean overhead on `S`. The first-order
shift cost bound holds even with additional sensors `T` present. -/
def Charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧
    (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 K) L) (a : ℝ), 0 ≤ a →
      (S ++ T).bar V P - (S.lower (fun j => a * (h j + R j)) ++ T).bar V P ≤
      a * (U - 4 * ∑ j, exp (-R j) / d j)

/-- Sensor laws used for Activation. -/
class Law : Prop where
  tendsto {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P))
  /-- Domination of positive parts, sensor by sensor. -/
  mono {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (V : View Plane L) (P : Pricing R A) {S T : Sensors R L}
      (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
        ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.bar V P ≤ T.bar V P
  convex {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P)
  exists_charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U
  /-- Product formula comparison at pressure level. `B` supplies limiting
  upper bounds on the finite-place side; see above for shift and penalties. -/
  pf {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h R M c : ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : 0 ≤ R)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun _ => c / M * (h + R))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R) / d j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Dirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prime-weight Dirichlet series: analytic interface

Following the reduction chapter "A persistent excess of primes".

Convention: `w p` **includes** all weights, in particular
`(p - 1) / p ^ 2 * log p`. Thus our basic Dirichlet series is

`D(z) = ∑ p, w p * p ^ (1-z)`.

It is enough to continue this to the open half-plane `1/2 < re z`.
We need no growth estimates at infinity; we will shift only across
bounded rectangles.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The numerical weight `d_p log p` from the local tensor estimate. -/
def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Statement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The activation bound

This interface plays the role of r:activation, r:consequence and r:budgetB in
the proof of ERH's main theorem.

We bound the cost of adding a family `T` of new sensors. The hypothesis is a
local availability of gains at finite places (weighted by place weights and
the local lowering unit without the thermal factor). The willing places needn't
be the same across a sensor's positive window. Instead of stating an intermediary
derivative bound at every differentiability point as in r:activation, we assume
a robust gain condition and perform both the bend and differentiation internally.
Unlike the general form of r:budgetB we only need to compare to the zero profile.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes

/-- Available gain at each horizontal coordinate in the window of a sensor.

The virtual tag required for any willing place must work on a small horizontal
neighborhood and with some slack. Both the radius and slack are positive and
uniform for the sensor. -/
def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)

/-- Activation bound from uniform surplus over an archimedean height bound `h`. -/
class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Thermal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermal-vs-cold step: interface in the proof of activation

We isolate this statement to keep the differentiation argument independent
of the virtual-path and local comparison machinery.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/-- A cover of the strict loss by virtual tags.

The choices are a finite family, each promising a tag profile satisfying a
requirement. At each point of strict loss there must be a choice whose profile
will cover the plus profile with a positive margin, and whose tag pays for the
loss at the `c` in question. -/
def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P

/-- If changes in all new sensors can be funded, compare thermal cost of the
originals to cold cost of the modified family, including previous sensors `S`. -/
def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Variation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning pressure drops into a bound by differentiation

The activation inequality uses a finite set `ι` of intercepts to perturb. A downward shift
in the direction `a v` corresponds to charging the gain available at a finite place `v`.
A downward shift in a common diagonal direction corresponds to an archimedean penalty for
powers of the input variables. A product formula compares the associated changes in cost.
Here we give the differential argument, abstracted from the tensors. The derivative exists
after a simultaneous small perturbation of the intercepts.

We can't just assume the cost function convex: e.g., the pressures of "dummy" masks
subtracted from total pressure are themselves convex in intercepts. Crucially we do have
convexity in the common diagonal direction.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter MeasureTheory Set
open scoped NNReal Topology

variable {ι : Type}

/-- `C x t` denotes `B` with all facets lowered by `t`, agreeing in the perturbation region Ω.
This is convex for lowering arbitrarily far, including outside that region. -/
structure Lowering (Ω : Set (ι → ℝ)) (B : (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ → ℝ) : Prop where
  mono : MonotoneOn B Ω
  convex (x) (hx : x ∈ Ω) : ConvexOn ℝ (Ici 0) (C x)
  agrees {x y} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 ≤ t)
    (hxy : ∀ i, y i = x i - t) : C x t = B y

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Batch
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scales and intervals for high sensor batches

This module is used in scheduling the high sensor batches (§ "High sensors" in the
activation argument). Each batch corresponds to one interval of horizontal coordinates.
It will use one sensor per lane.

We work in logarithmic scale coordinates. For a batch centered at `z`, a sensor reads at
horizontal coordinate `s` as follows: its read ceiling is

`a * s - C * |s - exp z|`

with fixed `C` and depth `a` determined by the stage of the batch.

* `b.window r` is a closed interval containing the nonnegative locus of this tent
  as a subset of its interior.
* On the concentric `b.core r`, we are above `(3/4)*a*s`. The `b.halfCore r` leaves
  extra margin in logarithmic distance, so it can be used to certify the next stage.
* `backed` (predicate) records the half-core reads in a history.

Here `r : Radius` is the common control on logarithmic sizes.

The sensors themselves aren't needed to construct a schedule. Verifying the tent bounds
and instantiating the activation inequality for this kind of batch is separate from
the scheduling theorem.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

/-- Log-radius of the outer windows. Small enough that scales therein are comparable. -/
structure Radius where
  outer : ℝ
  outer_pos : 0 < outer
  outer_small : outer ≤ 1 / 4

namespace Radius

variable (r : Radius)

/-- Log-radius of each core interval. -/
def inner : ℝ := r.outer / 1000

lemma inner_pos : 0 < r.inner := div_pos r.outer_pos (by norm_num)

end Radius

inductive Stage
| first
| second
| third

namespace Stage

def depth : Stage → ℝ
| first => 1 / 2
| second => 1 / 5
| third => 1 / 16

lemma depth_bounds (i : Stage) : 1 / 16 ≤ i.depth ∧ i.depth ≤ 1 / 2 := by
  cases i <;> norm_num [depth]

/-- Stage transition with at least a factor two of depth slack. -/
def CanBack (source target : Stage) : Prop := target.depth ≤ source.depth / 2

end Stage

/-- A batch, with center in logarithmic coordinates. -/
structure Batch where
  stage : Stage
  center : ℝ

namespace Batch

variable (b : Batch) (r : Radius)

def scale : ℝ := exp b.center

lemma scale_pos : 0 < b.scale := exp_pos _

def left : ℝ := exp (b.center - r.outer)
def right : ℝ := exp (b.center + r.outer)
def window : Set ℝ := Set.Icc (b.left r) (b.right r)
def core : Set ℝ := Set.Icc (exp (b.center - r.inner)) (exp (b.center + r.inner))
def halfCore : Set ℝ :=
  Set.Icc (exp (b.center - r.inner / 2)) (exp (b.center + r.inner / 2))

end Batch

/-- A group of batches to install at once. -/
abbrev Block := List Batch

/-- Installation schedule, newest block first. -/
abbrev Hist := List Block

/-- Already installed half-core can back `target` at `s`. -/
def backed (r : Radius) (hist : Hist) (target : Stage) (s : ℝ) : Prop :=
  ∃ b ∈ hist.flatten, b.stage.CanBack target ∧ s ∈ b.halfCore r

/-- The schedule covers large horizontal coordinates modulo dilation by `ell`. -/
def Covers (r : Radius) (hist : Hist) (ell : ℝ) : Prop :=
  ∀ᶠ s in Filter.atTop, ∃ n : ℕ, ∃ b ∈ hist.flatten, s / ell ^ n ∈ b.core r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Below
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

/-- Finite places over a finite set of finite places. -/
def overPlaces (f : K →+* L) (S : Finset (FinPlace K)) : Finset (FinPlace L) :=
  (S.biUnion fun v => pPlaces L v.resPrime.val).filter fun w => w.comap f ∈ S

@[simp] lemma mem_overPlaces {f : K →+* L} {S : Finset (FinPlace K)} {w : FinPlace L} :
    w ∈ overPlaces f S ↔ w.comap f ∈ S := by
  rw [overPlaces, Finset.mem_filter, Finset.mem_biUnion]
  exact and_iff_right_of_imp fun h => ⟨_, h, by simp⟩

@[simp] lemma overPlaces_pPlaces (f : K →+* L) (p : ℕ) :
    overPlaces f (pPlaces K p) = pPlaces L p := by
  ext
  simp

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Frob
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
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

/-- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

/-- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

/-- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

/-- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

/-- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Eligible
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tag eligibility from the low sensors
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

/-- The low sensors provide tag-`m` certificates for a signal at the core band,
at primes with specified Frobenius `g`.

Quantify also over systems with additional sensors, to have this predicate
ready to use after each stage of the high sensor construction.
Radius need only be uniform in the place and horizontal coordinate. -/
def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Install
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a schedule

Given output signals and a shape template (assigning a tent to each batch),
extend a sensor family by the sensors from the schedule. For each block
we append one new sensor per batch per signal.

This file also contains cost-normalization arithmetic: a bound for the cost of
adding a block, expressed using the block length and ratio of scale bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)

/-- The new sensors for a block. -/
def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2

/-- All sensors present after the given installation history.
Includes the initial family. -/
def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Parameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Budget and height parameters
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/-- Initial normalized budget. -/
def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60

/-- Height allowance for each new signal. -/
def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Repeat
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduling a stage by adding batches one at a time

Near zero (i.e. as the log center tends to minus infinity), we will be able to add
a single batch cheaply, conditional on the batches installed thus far. Here we just
record the combinatorics of repeating such a step:
* hit specified log centers modulo any period one at a time;
* retain separation, so this stage itself can serve as a source of gain;
* by hitting the classes of a regular grid we cover the dilation classes.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter

variable {r : Radius}

/-- A family of centers with controlled mutual separation and upper bound.
We always have room for one more on the left, in the logarithmic coordinate. -/
structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten

variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}

/-- Rate function (cost on histories) admits this stage expansion, with a certain
upper bound on the per-batch incremental cost, at any sufficiently small scale
depending on the history. -/
def Grow (cost : Hist → ℝ) (base : Hist) (stage : Stage) (step : ℝ) : Prop :=
  ∀ hist : Hist, base.flatten ⊆ hist.flatten →
    ∀ᶠ z : ℝ in atBot, cost ([⟨stage, z⟩] :: hist) ≤ cost hist + step

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Schedule
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface for the scheduling theorem

This is the numerical part of the high sensor proof. We schedule arbitrarily small
but finitely many scales to cover dilation classes, controlling the total sensor cost.
The connection with number theory and prices is only through

* the prime excess at one regular scale (in the sense of `Primes.Scale`);
* Chebotarev lower bounds near zero for each of two weight functions;
* a cost bound for adding a single block of batches in a situation of surplus.

We normalize cost and budget by the number of lanes. In the second and third stages
each block will be just one batch. We'll use a fixed upper bound 3 on total incremental
cost; no need to optimize constants or prove the cost tends to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/-- Radius for the high sensors. Does not vary as `s.m` tends to infinity. -/
def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..

/-- Lower bound on the weights. No rate, no uniformity in the band. -/
def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w

/-- A situation of surplus: throughout the windows of all new batches, there is
enough combined weight in the two bands.

Here `s.core` is the paper's `L°`, from the low sensors. The `boost` band records
half-radius cores of some already installed high sensors. -/
structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb

/-- Cost bound for adding any new block with a surplus guaranteed throughout.
The budget `U` can depend on the whole prior history. Only its initial value
is specified. -/
def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)

/-- Desired property of a regular scale. -/
def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Chebotarev
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Qualitative Chebotarev input for activation

Activation (the manuscript's `r:boost` and choice of auxiliary split prime)
uses a consequence of the qualitative Chebotarev asymptotic for the fixed
Galois extension. In the `band` statement only the lower bound is needed.
No uniformity in the band (hence none in e.g. digit count).

See `ChebotarevProof` for the derivation from `FrobAnalytic`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Excess
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prime excess
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime excess at a regular scale (equation a:excess).
`h` is the *inverse* of the selected arithmetic Frobenius.
The weight already includes `(p-1)/p^2 * log p`. -/
def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Statement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High sensor theorem: statement
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor

/-- Given an initial sensor family `S` satisfying an archimedean budget bound
and supplying the required certificates for signals `z` at the core band,
extend it cheaply to cover those signals at the auxiliary prime.

For all sufficiently large scales with prime excess; uniform in labels, lane
count, signals satisfying the width bound, and choice of auxiliary prime
(really any integer > 1 and not too large). -/
def Law : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (_ : Chebotarev K)
    (q : ℕ) (P : ScaleParams) (C : ℝ),
  ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Near
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight sensor centered at one scale

The simple tents used for low and high sensors. The positive part reaches
slope near `a` about scale `S`, falling steeply to zero on either side.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent

open Real

variable {a C S : ℝ}

/-- Straight tent with target depth `a` at `S`, losing `C` times distance from `S`. -/
def near (ha : 0 < a) (hC : a < C) (hS : 0 < S) : Tent :=
  have hC' := ha.trans hC
  have hp := mul_pos hC' hS
  .straight ⟨a + C, -(C * S)⟩ ⟨a - C, C * S⟩ (add_pos ha hC') (sub_neg.mpr hC)
    (neg_neg_of_pos hp) ((neg_neg_of_pos hp).trans hp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Tents
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight tents for the high sensor batches

Nominal, unbent sensor shapes. The gain argument is responsible for bending,
fragmenting into narrow active sets and applying the activation inequality;
here we just need the bounds for a nominal tent with strictly positive slack.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable (r : Radius) (b : Batch)

def steep (r : Radius) : ℝ := 4 / r.outer

lemma depth_lt : b.stage.depth < steep r :=
  lt_of_le_of_lt b.stage.depth_bounds.2
    ((lt_div_iff₀ r.outer_pos).mpr (by linarith [r.outer_small]))

/-- The tent for a batch. -/
def shape : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) b.stage.depth_bounds.1)
    (depth_lt r b) b.scale_pos

/-- Fixed bound on the site coordinates. -/
def bound : ℝ := 2 * steep r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Tune
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

For convenience we take archimedean parameter `3 * b`, and tune the resolution
using `η = exp (-b)`. There will be only `O(1 / η²)` sensors per low signal,
up to polynomial factors in `b`. This variant of the choice in the paper
uses our *polynomial* bounds on the parameters of the low signals.

Here we record sufficient inequalities as `Tuned`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

/-- Sensor resolution parameter. -/
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16

/-- Sufficient inequalities on `η` at scale `b`, given the common log-length
`L` of the bands and the polynomial bound `B`. The rate of mesh refinement has
to overcome even the number of signals in the cost analysis; but its spacing
should not be so small that the entropy costs per installed sensor would add
up to too much. -/
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Net
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

Here we use a mesh of size `η²` and a relative slope increase of `4η`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

/-! ### Logarithmic net -/

/-- One sensor index per grid point per interval. -/
def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)

@[no_expose]
instance instFintypeIndex (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance

variable {B : Band} {x : ℝ}

def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)

lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _

/-! ### Low sensor tents -/

variable {v s : ℝ}

lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]

/-- Tent centered at the grid point indexed by `j`. -/
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Reach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reach of installed low sensors

`Reaches` expresses coverage of a neighborhood of the low signal's band.
This will be used both to extract low residue copies and to apply the tag
test at eligible places.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Real NumberField

namespace Activation.LowSensors

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}

/-- Sensors reach a low signal's required depth near its band. -/
def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y

variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}

namespace Resolution

variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)

/-- The low sensors. -/
def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x

end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Low sensors: interface -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Primes NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Eventual existence of low sensors with:

* low total installation cost;
* bounded archimedean expenses;
* coverage for extracting the low residues;
* tag-m certificates on conjugate outputs under the eligibility conditions.
-/
def Law : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Sensor_ProductFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sensor product formula

Completes the sensor laws. For `Law.pf`:

1. Apply the product formula to all sensors (old and new), with
   intercept penalties (see `Arch.pf_sensor`).
2. Restore the non-uniform penalties using the mask and dummy estimates.
3. Take `t` to infinity.
4. Restore the shifts on old sensors using their charge bound.
-/

noncomputable section

/-!
## Damping a sensor

Lower *all* intercepts of the mask by an amount `r`, then the
head branch by an extra `p` and the non-row taps of the side branch
by an extra `q`. Estimate the cost of those extra changes using a
`ValidCut` called `d`. We are free to choose `q` sufficiently small.

There are two types of costs.

* Covering the original (uniformly lowered) profile from the damped
  profile, with zero also available. This needs to pay only to
  the right of `d`, since the original mask profile is nonpositive
  further left, and the original profile exceeds the damped by
  at most `p` (when `q ≤ p`). We will apply this via the envelope
  theorem.
* The dummy change. The dummy integrand for a sensor is max of the two
  branches minus the row line. Uniform shifts have no effect. To the
  right of `d`, pay `p`. To the left, the side branch already
  dominated, so pay just `q` (zero on a neighborhood of zero,
  where the unchanged row line dominates).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Tent

/-- Cost paid on a half line. -/
def fee (p d x : ℝ) : ℝ := if d < x then p else 0

@[simp] lemma fee_zero (d x : ℝ) : fee 0 d x = 0 := by simp [fee]

end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-!
## Barred limits

Existence by a mask bound uniform over scale `t > 0`. The key
simplification here (as compared to general masks) is that despite
the two potentially unbounded branches, each sensor profile `W`
is actually bounded above. Thus the upper bound suffices for a
**finite** ultralimit.

Also derive monotonicity, convexity, and generic `Charged` from
the mask bounds at fixed `t`.
-/

/-! ## Product formula -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic bound: statement
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes

/-- The arithmetic side of the finite comparison.

As needed for the critical line, following r:bound. For the digit prime,
choose the prices uniformly. As the scale tends to infinity with prime
excess, and with fixed growth parameters (including `C`), the gain per
lane of *any* admissible configuration stays bounded above.

We only target a constant upper bound, not vanishing gain.
See the comparison definitions for minor variations in admissibility
conditions, and `Scale` for the scales and excess used here.
-/
def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Parameters for the finite estimates in the high-digit construction. -/
structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  /-- Slack parameter, also the number of chunks (indexed by `Fin B`). -/
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B

namespace Params

variable (p : Params)

/-- The order of the Hermite interpolation in the bit identity. -/
def k : ℕ := 4 * p.m * p.B

/-- Number of scaled slots. -/
def d : ℕ := 2 * p.m * p.B

/-- Lower threshold on slope (displacement per multiplication). -/
def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)

/-- Upper threshold on slope (displacement per multiplication). -/
def b : ℝ := 10 / ((p.q : ℝ) * p.k)

/-- Distance to low residue site. -/
def V : ℝ := ((p.m : ℝ) * p.M) ^ 40

/-- Wall height. -/
def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60

/-- Depth chosen for `γ`, which generates the `r`-th power of the prime over `q`. -/
def r : ℕ := p.B ^ 400

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Pack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a
abbrev le (a b : ℝ) := a ≤ b

end RealTerm
end
end

namespace Pack
open RealTerm

@[expose] def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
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

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Chunks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

/-- The start of chunk `i`. Here `u` is the slack base `b` from the scale data (not
`p.b`, which is the upper speed bound). We use `p.B` chunks. -/
def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u

/-- The left endpoint of the low band for chunk `i`. The right endpoint
is `p.q` times this. -/
def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Expansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately.
-/

open Module

open NumberField Filter Real

section

/-- Uniform bit decomposition at log-width bound `B`. -/
structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)

attribute [instance] Expansion.fintype

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface for bit and pad preparation

The sole physical tensor extension here is adjoining independent labels (pads).
Once their residues are revealed, padding is completely transparent, so for
pricing both without and with low reads, this extension tensors in an
independent view `fresh` or `freshPlus`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Indexing of pads = shared low signals: entry in the list, lane, bit and chunk. -/
abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B

/--
Given localized `x` (the paper's `x⁺`) on `U`, decompose into bits, tensor in a
fresh factor and prepare low signals. The size bound at input uses exponent
`C`; `u` corresponds to the scale slack base `b`.

The conclusion is packaged as a structure. Intended consumer is aggregation
of all the jobs over the high seed; for any fixed job the chosen inputs
`bit` and its pads as well as prices are accessible here.
-/
structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  /- New tensor factor, either raw or enhanced by low reads. -/
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  fresh : View Plane Fresh
  freshPlus : View Plane Fresh
  /- Bit decomposition of the localized list. -/
  Bit : Type
  [fintype : Fintype Bit]
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  /- Pads. -/
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  /- Lows formed by masking the bits with pads. -/
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  /- Birth pricing. -/
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus
  price (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    J.center freshPlus = H.center fresh + charge low

attribute [instance] Bits.finite Bits.nonempty Bits.fintype

/-- Preparation theorem. The final hypothesis counts, for each momentum, how many entries
can have small support at that momentum. This replaces integration over
sectors and follows from the wall guarantees and overlap bound. -/
def BitsThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
  ∃ B₀ : ℕ,
  ∀ (p : Params), B₀ ≤ p.B → Q.q = p.q →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  Nonempty (Bits Q p C u V n x U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Expr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operator formulas

For the ERH high-digit upgrade, one must evaluate certain polarized slope-window
coefficients by *small computations*. These coefficients act on a vector indexed by a
finite type of angular cells. The elementary operations are integer linear combinations,
selection of component blocks, and application of a "letter" matrix.

This file defines formulas corresponding to computations, with a direct interpretation
as matrices over a ring (e.g. endomorphisms of an additive group). The data beyond the
matrix itself are important; in application the operations have to be performed over
algebraic integers, using fan splits that need not be linear. A formula is a tree, rather
than a DAG; the constructions will tolerate the cost of duplicating intermediate
computations, provided they are suitably balanced.

## Notation

* `Expr C L`: formulas for cells `C` and letter alphabet `L`.
* `Expr.eval T f`: matrix interpretation of `f` when the letters are matrices `T`.
* `Expr.mass`, `Expr.deg`, `Expr.leaves`: costs for widths and split counts.
* `Expr.Forces`: witness that every contributing path contains a block with a property.
* `Expr.Homogeneous`: witness of homogeneous weighted degree, with scaling lemma.

Comparison with paper ERH § "Evaluating windows on vectors":
here paths go from root **operation** to inputs when viewing an expression recursively,
but from input to output in the actual vector computation. More precisely, the paths
for tracking costs follow one branch at sums and **both** factors (right first) at
products. A leaf `block` applies just one matrix block (equivalently, restrict input
cell, apply letter, restrict output cell).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- A formula for computing on vectors indexed by cells `C`,
using letters from `L`. -/
inductive Expr (C L : Type)
  /-- Keep selected cells, zero the rest, multiply by `z`. -/
  | diag (z : ℤ) (keep : C → Bool)
  /-- Apply just the row `i`, column `j` block of letter `l`. -/
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)

namespace Expr

variable {C L : Type}

/-- Evaluation in matrices. -/
def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T

/-- Number of (letter) leaves in the formula. In computation with signals, this
is the number of fan splits to charge for (excluding any initial split). -/
def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves

/-- Mass for propagating widths: additive at sums, multiplicative at products,
and always at least `1`. The latter condition is important because in signal
computations a fan split with input zero can still have output
blocks carrying nonzero signals. -/
def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass

/-- Maximum degree along any path (including paths with zero coefficients). -/
def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w

/-- Syntactic witness that every contributing path contains a block satisfying `P`. -/
def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P

/-- Syntactic witness of homogeneity for the indicated letter weights.
For instance, `diag 0 keep` has every weighted degree under this definition. -/
def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock letters and correction matrix interface

This file defines the abstract `Criterion` encapsulating the tag-verification property of the
clock correction circuit. At this interface we evaluate in a ring of matrices indexed by
the cells of a single job, abstracting away the geometric meaning of the cells: they are
simply a finite type `C`, equipped with a "time" function `t : C → ℝ`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The alphabet used by one job. `B` indexes the number of chunks. -/
inductive Letter (B : ℕ)
  | bit
  | low (j : Fin B)
  | pad (j : Fin B)
  deriving DecidableEq

namespace Letter

variable {B : ℕ}

/-- Degree contributed to the denominator. -/
@[simp]
def scaled : Letter B → ℕ
  | bit => 0
  | low _ | pad _ => 1

/-- Degree contributed to the numerator width bound. -/
@[simp]
def cost : Letter B → ℕ
  | bit | pad _ => 0
  | low _ => 1

/-- Whether this letter is one of the pads. -/
def isPad (x : Letter B) : Prop :=
  ∃ j, x = pad j

/-- The alphabet is an optional choice of one of the two non-bit letter types with chunk. -/
def equiv (B : ℕ) : Letter B ≃ Option (Fin B ⊕ Fin B) where
  toFun
    | bit => none
    | low j => some (.inl j)
    | pad j => some (.inr j)
  invFun
    | none => bit
    | some (.inl j) => low j
    | some (.inr j) => pad j
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance instFintype : Fintype (Letter B) := Fintype.ofEquiv _ (equiv B).symm

@[simp]
theorem card (B : ℕ) : Fintype.card (Letter B) = 2 * B + 1 := by
  simp [Fintype.card_congr (equiv B), two_mul]

end Letter

noncomputable section

variable {C R : Type*} [Ring R] {B : ℕ}

open Classical in
/-- Keep just the selected blocks (row = destination cell, column = source cell). -/
def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp

variable [Fintype C] [DecidableEq C]

/-- Subgroups of matrices graded by two natural numbers, amounting to an abstract path
calculus. They replace having to use concrete sequences of blocks as paths. Think of
`grade d c` as matrices of path degree ≤ d with at least c credits (tags). -/
structure Pot (C R : Type*) [Ring R] [Fintype C] [DecidableEq C] where
  grade : ℕ → ℕ → AddSubgroup (Matrix C C R)
  mono {d e c g : ℕ} : d ≤ e → g ≤ c → grade d c ≤ grade e g
  one_mem : 1 ∈ grade 0 0
  mul_mem {d e c g : ℕ} {x y : Matrix C C R} :
    x ∈ grade d c → y ∈ grade e g → x * y ∈ grade (d + e) (c + g)
  mask_mem {d c : ℕ} (p : C → C → Prop) {x : Matrix C C R} :
    x ∈ grade d c → mask p x ∈ grade d c

/-- Input assumptions on letter matrices for the tag calculation.

One chunk's low letter is split into two side pieces and a middle piece. Middle has positive
credit; a side piece has full credit `m` after masking to keep just the blocks that don't
move to the expected side. The set `pool` serves only to witness pairwise commutation. -/
structure WindowTest (t : C → ℝ) (a b : ℝ) (m : ℕ) (T : Letter B → Matrix C C R)
    (p : Pot C R) where
  chunk : Fin B
  lo : Matrix C C R
  mid : Matrix C C R
  hi : Matrix C C R
  pool : Set (Matrix C C R)
  commute {x y} : x ∈ pool → y ∈ pool → Commute x y
  letter_pool x : T x ∈ pool
  lo_pool : lo ∈ pool
  mid_pool : mid ∈ pool
  hi_pool : hi ∈ pool
  idem : T .bit * T .bit = T .bit
  low_sub_pad j : T (.low j) - T (.pad j) = T .bit
  split : lo + mid + hi = T (.low chunk)
  letter_mem x : T x ∈ p.grade 1 0
  lo_mem : lo ∈ p.grade 1 0
  mid_mem : mid ∈ p.grade 1 1
  hi_mem : hi ∈ p.grade 1 0
  lo_mask_mem : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m
  hi_mask_mem : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m

/-- In each window test, the difference between the bit and the correction is a tagged part
(full credit `m`) plus a slow part (all nonzero blocks have small displacement), both of
bounded degree. Here `[a,b)` is the single window used. -/
def Criterion (t : C → ℝ) (a b : ℝ) (m k : ℕ) (T : Letter B → Matrix C C R)
    (corr : Matrix C C R) : Prop :=
  ∀ (p : Pot C R), WindowTest t a b m T p →
    ∃ x ∈ p.grade (2*k) m, ∃ y ∈ p.grade (2*k) 0,
      T .bit - corr = x + y ∧ ∀ i j : C, y i j ≠ 0 → t i - t j < 2 * k * a

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_API
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock correction formula interface

One formula for all the Correction terms together. Under matrix evaluation
it has an identity sufficient for the tag proof. It also satisfies extra
conditions on syntax needed in the width, peel and tag arguments.

The statement here makes no reference to the internal ordered factorization.
It will let the algebra and geometry proofs be developed independently.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Specification of a correction formula.
* `d` counts the scaled letters along contributing paths, namely low
  letters (at most `d - m` occurrences) and pads.
* `leaves` and `mass` are different bounds: the first controls the
  number of actual split operations while the second controls widths.
* Every contributing path has a pad block with displacement at least `a`.
  Building this into the syntax simplifies the proof of Peel.
* For the tag test, apply `criterion` (with normalized letters, and
  `Expr.Homogeneous.eval_scale` to relate to integral computations). -/
structure IsCorrection (p : Params) {C : Type} [Fintype C] [DecidableEq C]
    (t : C → ℝ) (f : Expr C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ 2 * p.k
  cost : f.deg Letter.cost ≤ p.d - p.m
  homogeneous : f.Homogeneous Letter.scaled p.d
  leaves : (f.leaves : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30)
  mass : (f.mass : ℝ) ≤ Real.exp (p.m * (p.B : ℝ) ^ 30)
  forces : f.Forces (fun i j l => l.isPad ∧ p.a ≤ t i - t j)
  criterion {R : Type} [Ring R] (T : Letter p.B → Matrix C C R) :
    Criterion t p.a p.b p.m p.k T (f.eval T)

/-- The correction formula theorem: given the parameters, cells, and any times
in the allowed span, there exists a correction formula. -/
def FormulaThm : Prop :=
  ∀ (p : Params) {C : Type} [Fintype C] [DecidableEq C] (t : C → ℝ),
    (Fintype.card C : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) →
    (∀ i j, t i - t j ≤ 4 / p.q) →
    ∃ f, IsCorrection p t f

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Rep
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Representability calculus for the correction formula

We shall use Newton doubling to compute window coefficients by small formulas.
Here `Rep n c x` means representability by a formula meeting a certain budget.
Values `x` are matrices depending on letter inputs; the formula must work uniformly
over any ring in `Type` and any assignment of letter matrices with the given cell indices.

The budget includes a proxy `n` for number of rounds and charges `c` including degree `d`.
In the application `n` will be polylogarithmic in the multiplicity `m`. We arrange that

* one round can pay for any of: a sum (in positive degree; #terms within a fixed
  quasi-polynomial bound), an integer coefficient (of a size according to degree),
  or masking (in positive degree);
* **products are free** — charges add, but it costs no extra rounds.

Key to this last property is that both our bounds are extensive in the degree.
For `v = D^n` where `D` is that quasi-polynomial bound, we require
`leaves ≤ v*d` and `mass ≤ v^d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

/-- An instance of the formula construction. -/
structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q

attribute [instance] Setup.finite Setup.dec

/-- Base of the quasi-polynomial bounds. Covers `100`, the number of blocks,
and `(2k+1)^(number of letters)` for the number of submultisets that can
participate in a single convolution coefficient. -/
def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))

/-- An assignment of letter matrices. -/
structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R

attribute [instance] Input.ring

/-- Families of matrices on inputs. -/
abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R

/-- Certification predicate for blocks. -/
def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j

/-- Charges that add under multiplication. The last component indicates
a force *requirement*, the others are for sizes. -/
@[ext]
structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop

namespace Charge

instance instZero : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩

instance instAdd : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩

@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false

@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl

instance instAddCommMonoid : AddCommMonoid Charge where
  nsmul := nsmulRec
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [add_assoc, or_assoc]
  add_comm _ _ := by ext <;> simp [add_comm, or_comm]

end Charge

variable {p : Setup}

/-- Certificate of representability, using an arbitrary capacity `v`
for convenience with adding formulas. -/
structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ

/-- Representability in `n` rounds. -/
def Rep (n : ℕ) (c : Charge) (x : Val p) : Prop :=
  ∃ f, Cert (p.base ^ n) c x f

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Series
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

/-- Polarized series in slots colored by `α`, with coefficients in `R`. -/
def Series (α R : Type*) := Multiset α → R

namespace Series

variable {α β R : Type*} [Ring R]

instance instAddCommGroup : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))

/-- Read the coefficient on slots with the specified multiset of colors. -/
def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl

@[ext]
theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h

/-- Construct a series given coefficients. -/
def ofCoeff (p : Multiset α → R) : Series α R := p

@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl

instance instMul : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum

theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl

@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  left_distrib _ _ _ := by ext; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by ext; simp [coeff_mul, add_mul, Multiset.sum_map_add]

/-- Formal partial derivative: insert a new slot. -/
def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl

theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  ext
  simp [coeff_mul, coeff_D, add_comm]

open Classical in
/-- Series concentrated at the empty multiset. -/
def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; split <;> simp

open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl

@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]

@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  ext
  simp [coeff_D, coeff_const]

theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]

theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]

instance instRing : Ring (Series α R) where
  mul_assoc f g h := by
    ext s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by ext; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by ext; exact (coeff_mul_const _ _ _).trans (mul_one _)

@[simp]
theorem const_one : const (1 : R) = (1 : Series α R) :=
  rfl

@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _

@[simp]
theorem D_one (x : α) : D x (1 : Series α R) = 0 :=
  D_const _ _

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

variable (t : C → ℝ)

/-- A term in the correction template. It consists of:
* a window with the slots `slots` and one extra slot at a pad,
* followed (right multiplication) by a high factor with `high` bit slots,
* followed by an optional bit letter.
-/
@[ext]
structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Packed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing series coefficients

Here we extend the representability calculus to packed data — all coefficients of
a series up to a certain degree. Product of series costs two rounds: one to sum
over distinct terms, one for the binomial multiplicities. It is helpful to allow
an overall extra charge, since we need to compute the expression with a marked
extra slot.

Then we apply this to the Newton iteration of Window. As it already uses products,
addition/subtraction, and masks, this is fairly direct, taking a bit of care with degree
zero. For convergence we appeal to the quadratic accuracy theorem. Thus our use of the
Newton method rather than the paper's degree-by-degree recursion simplifies formula
complexity control. Our bounds on the number of letter operations are quasi-polynomial in the
application; we don't need polynomial bounds in the arguments of the paper's window circuits
lemma.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

/-- Charges associated to a multiset of slots. -/
def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩

@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl

@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  ext <;> simp [charge]

/-- Series depending on letter inputs. -/
abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)

variable {p : Setup}

/-- Simultaneous guarantee for all coefficients up to degree `2*k`.
There is no requirement that `c` have positive degree. -/
def Packed (n : ℕ) (c : Charge) (f : Family p) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Sector
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed / sector data

Part of the interface between the pulse and the high-digit upgrade.
See Definition a:seed and section "The angular clock" (~8247).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

/-- A non-degenerate slope interval. -/
structure ClockSector where
  lo : ℝ
  hi : ℝ
  sep : lo < hi

namespace ClockSector

/-- Open sector in the right half-plane. -/
def interior (I : ClockSector) (P : Plane) : Prop :=
  0 < P 0 ∧ P 1 / P 0 ∈ Set.Ioo I.lo I.hi

/-- Magnitude bound on both endpoints. -/
def MBound (I : ClockSector) (M : ℝ) : Prop :=
  -M ≤ I.lo ∧ I.hi ≤ M

end ClockSector

/-- Geometry of one packet: only the endpoint bounds on the ratios relative
to `Ix.hi`, `Iy.lo` are recorded. `q` is the fixed prime (cast), `M` a common
large positive scale for all packets. -/
structure ClockTriple (q M : ℝ) (Ix Iy Iw : ClockSector) : Prop where
  Mx : Ix.MBound M
  My : Iy.MBound M
  Mw : Iw.MBound M
  mg : 1 / M ≤ Iy.lo - Ix.hi
  nx : Ix.hi - Ix.lo ≤ (Iy.lo - Ix.hi) / q^2
  ny : Iy.hi - Iy.lo ≤ (Iy.lo - Ix.hi) / q^2
  fw : ∀ a ∈ Set.Icc Iw.lo Iw.hi,
    (a - Ix.hi) / (Iy.lo - Ix.hi) ∈ Set.Icc (1 - 2 / q) (1 - 1 / (2 * q))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

/-- Inverse of the fixed split prime. -/
def ρ : ℝ := 1 / p.q

@[reducible] noncomputable def ec76579_1706_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec76579_1706_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_2 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec76579_1706_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 1000)

@[reducible] noncomputable def ec76579_1706_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec76579_1706_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_8

@[reducible] noncomputable def ec76579_1706_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec76579_1706_1_7

@[reducible] noncomputable def ec76579_1706_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) ec76579_1706_1_5

@[reducible] noncomputable def ec76579_1706_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_1706_1_11

@[reducible] noncomputable def ec76579_1706_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_14

@[reducible] noncomputable def ec76579_1706_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) ec76579_1706_1_1

@[reducible] noncomputable def ec76579_1706_1_29 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec76579_1706_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec76579_1706_1_3

@[reducible] noncomputable def ec76579_1706_1_30 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) ec76579_1706_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1706_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec76579_1706_1_4

@[reducible] noncomputable def ec76579_1706_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) ec76579_1706_1_13

@[reducible] noncomputable def ec76579_1706_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76579_1706_1_12

@[reducible] noncomputable def ec76579_1706_1_33 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec76579_1706_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_5

@[reducible] noncomputable def ec76579_1706_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec76579_1706_1_6

@[reducible] noncomputable def ec76579_1706_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_3

@[reducible] noncomputable def ec76579_1706_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1706_1_4

@[reducible] noncomputable def ec76579_1706_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec76579_1706_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_23

@[reducible] noncomputable def ec76579_1706_1_58 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec76579_1706_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec76579_1706_1_36

@[reducible] noncomputable def ec76579_1706_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) ec76579_1706_1_31

@[reducible] noncomputable def ec76579_1706_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76579_1706_1_32

@[reducible] noncomputable def ec76579_1706_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) ec76579_1706_1_28

@[reducible] noncomputable def ec76579_1706_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec76579_1706_1_24

@[reducible] noncomputable def ec76579_1706_1_66 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1706_1_33 p)

@[reducible] noncomputable def ec76579_1706_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_36

@[reducible] noncomputable def ec76579_1706_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec76579_1706_1_35

@[reducible] noncomputable def ec76579_1706_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34

@[reducible] noncomputable def ec76579_1706_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) ec76579_1706_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec76579_1706_1_37

@[reducible] noncomputable def ec76579_1706_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_27

@[reducible] noncomputable def ec76579_1706_1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) ec76579_1706_1_34

@[reducible] noncomputable def ec76579_1706_1_85 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_2 (ec76579_1706_1_33 p)

@[reducible] noncomputable def ec76579_1706_1_91 :
    Real :=
  ec76579_1706_1_0 ec76579_1706_1_22

@[reducible] noncomputable def ec76579_1706_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_73

@[reducible] noncomputable def ec76579_1706_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_55

@[reducible] noncomputable def ec76579_1706_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71

@[reducible] noncomputable def ec76579_1706_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec76579_1706_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec76579_1706_1_67

@[reducible] noncomputable def ec76579_1706_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) (nat_lit 1) ec76579_1706_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15332))

@[reducible] noncomputable def ec76579_1706_1_133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec76579_1706_1_66 p)

@[reducible] noncomputable def ec76579_1706_1_139 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1706_1_85 p)

@[reducible] noncomputable def ec76579_1706_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_1706_1_91

@[reducible] noncomputable def ec76579_1706_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12260))

@[reducible] noncomputable def ec76579_1706_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612))

@[reducible] noncomputable def ec76579_1706_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec76579_1706_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148))

@[reducible] noncomputable def ec76579_1706_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec76579_1706_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11236))

@[reducible] noncomputable def ec76579_1706_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

@[reducible] noncomputable def ec76579_1706_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712))

@[reducible] noncomputable def ec76579_1706_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1436672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1436672) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1436672))

@[reducible] noncomputable def ec76579_1706_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  ec76579_1706_1_75 ec76579_1706_1_21

@[reducible] noncomputable def ec76579_1706_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec76579_1706_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec76579_1706_1_139 p)

@[reducible] noncomputable def ec76579_1706_1_215 :
    Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_226 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_242 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec76579_1706_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) ec76579_1706_1_14 ec76579_1706_1_39 ec76579_1706_1_131

@[reducible] noncomputable def ec76579_1706_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec76579_1706_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) ec76579_1706_1_7 ec76579_1706_1_15 ec76579_1706_1_168

@[reducible] noncomputable def ec76579_1706_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec76579_1706_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec76579_1706_1_6 ec76579_1706_1_19 ec76579_1706_1_166

@[reducible] noncomputable def ec76579_1706_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) ec76579_1706_1_8 ec76579_1706_1_20 ec76579_1706_1_153

@[reducible] noncomputable def ec76579_1706_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_5) :=
  ec76579_1706_1_25 ec76579_1706_1_18 ec76579_1706_1_145

@[reducible] noncomputable def ec76579_1706_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76579_1706_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76579_1706_1_12 ec76579_1706_1_19 ec76579_1706_1_179

@[reducible] noncomputable def ec76579_1706_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) ec76579_1706_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) ec76579_1706_1_1 ec76579_1706_1_19 ec76579_1706_1_156

@[reducible] noncomputable def ec76579_1706_1_251 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_226 (ec76579_1706_1_33 p)

@[reducible] noncomputable def ec76579_1706_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec76579_1706_1_253 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1706_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_30 (ec76579_1706_1_33 p) ec76579_1706_1_149

@[reducible] noncomputable def ec76579_1706_1_254 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_215 (ec76579_1706_1_85 p)

@[reducible] noncomputable def ec76579_1706_1_255 :
    Real :=
  ec76579_1706_1_2 ec76579_1706_1_242

@[reducible] noncomputable def ec76579_1706_1_258 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_29 (ec76579_1706_1_66 p) ec76579_1706_1_147

@[reducible] noncomputable def ec76579_1706_1_259 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1706_1_254 p)

@[reducible] noncomputable def ec76579_1706_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1706_1_4) :=
  ec76579_1706_1_30 ec76579_1706_1_91 ec76579_1706_1_149

@[reducible] noncomputable def ec76579_1706_1_274 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec76579_1706_1_259 p)

@[reducible] noncomputable def ec76579_1706_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_3) :=
  ec76579_1706_1_29 ec76579_1706_1_142 ec76579_1706_1_147

@[reducible] noncomputable def ec76579_1706_1_278 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_25 (ec76579_1706_1_139 p) ec76579_1706_1_145

@[reducible] noncomputable def ec76579_1706_1_279 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1436672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) ec76579_1706_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1436672) ec76579_1706_1_13 (ec76579_1706_1_139 p) ec76579_1706_1_172

@[reducible] noncomputable def ec76579_1706_1_295 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_72 (ec76579_1706_1_253 p)

@[reducible] noncomputable def ec76579_1706_1_307 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_75 (ec76579_1706_1_259 p)

@[reducible] noncomputable def ec76579_1706_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) ec76579_1706_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) ec76579_1706_1_28 ec76579_1706_1_16 ec76579_1706_1_250

@[reducible] noncomputable def ec76579_1706_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec76579_1706_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) ec76579_1706_1_24 ec76579_1706_1_19 ec76579_1706_1_245

@[reducible] noncomputable def ec76579_1706_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  ec76579_1706_1_173 ec76579_1706_1_248

@[reducible] noncomputable def ec76579_1706_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) ec76579_1706_1_27 ec76579_1706_1_18 ec76579_1706_1_244

@[reducible] noncomputable def ec76579_1706_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76579_1706_1_72 ec76579_1706_1_261

@[reducible] noncomputable def ec76579_1706_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) ec76579_1706_1_23 ec76579_1706_1_15 ec76579_1706_1_247

@[reducible] noncomputable def ec76579_1706_1_322 :
    Real :=
  ec76579_1706_1_215 ec76579_1706_1_255

@[reducible] noncomputable def ec76579_1706_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_36) :=
  ec76579_1706_1_58 ec76579_1706_1_17 ec76579_1706_1_275

@[reducible] noncomputable def ec76579_1706_1_325 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_1706_1_322

@[reducible] noncomputable def ec76579_1706_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec76579_1706_1_62 ec76579_1706_1_310

@[reducible] noncomputable def ec76579_1706_1_334 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec76579_1706_1_36) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_58 ec76579_1706_1_142 (ec76579_1706_1_258 p)

@[reducible] noncomputable def ec76579_1706_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308

@[reducible] noncomputable def ec76579_1706_1_337 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1436672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1436672) ec76579_1706_1_31) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1436672) ec76579_1706_1_31 (ec76579_1706_1_66 p) (ec76579_1706_1_279 p)

@[reducible] noncomputable def ec76579_1706_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76579_1706_1_104 ec76579_1706_1_311

@[reducible] noncomputable def ec76579_1706_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) ec76579_1706_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) ec76579_1706_1_73 ec76579_1706_1_16 ec76579_1706_1_317

@[reducible] noncomputable def ec76579_1706_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec76579_1706_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) ec76579_1706_1_55 ec76579_1706_1_17 ec76579_1706_1_319

@[reducible] noncomputable def ec76579_1706_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76579_1706_1_125 ec76579_1706_1_324

@[reducible] noncomputable def ec76579_1706_1_362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76579_1706_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76579_1706_1_32 ec76579_1706_1_252 ec76579_1706_1_249

@[reducible] noncomputable def ec76579_1706_1_363 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec76579_1706_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec76579_1706_1_35 ec76579_1706_1_252 ec76579_1706_1_246

@[reducible] noncomputable def ec76579_1706_1_364 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_125 (ec76579_1706_1_334 p)

@[reducible] noncomputable def ec76579_1706_1_370 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1436672) ec76579_1706_1_59 (ec76579_1706_1_337 p)

@[reducible] noncomputable def ec76579_1706_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec76579_1706_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec76579_1706_1_11 ec76579_1706_1_322 ec76579_1706_1_154

@[reducible] noncomputable def ec76579_1706_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_5) :=
  ec76579_1706_1_25 ec76579_1706_1_325 ec76579_1706_1_145

@[reducible] noncomputable def ec76579_1706_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec76579_1706_1_101 ec76579_1706_1_353

@[reducible] noncomputable def ec76579_1706_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352

@[reducible] noncomputable def ec76579_1706_1_407 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_307 p (ec76579_1706_1_278 p)

@[reducible] noncomputable def ec76579_1706_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76579_1706_1_60 ec76579_1706_1_362

@[reducible] noncomputable def ec76579_1706_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363

@[reducible] noncomputable def ec76579_1706_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec76579_1706_1_26 ec76579_1706_1_383

@[reducible] noncomputable def ec76579_1706_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  ec76579_1706_1_173 ec76579_1706_1_386

@[reducible] noncomputable def ec76579_1706_1_437 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_104 (ec76579_1706_1_407 p)

@[reducible] noncomputable def ec76579_1706_1_442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76579_1706_1_104 ec76579_1706_1_434

@[reducible] noncomputable def ec76579_1706_1_450 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) ec76579_1706_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_307 p ec76579_1706_1_386

@[reducible] noncomputable def ec76579_1706_1_458 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1706_1_104 (ec76579_1706_1_450 p)

@[reducible] noncomputable def ec76579_1811_1g1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec76579_1811_1g1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec76579_1811_1g1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_1

@[reducible] noncomputable def ec76579_1811_1g1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec76579_1811_1g1_17 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec76579_1811_1g1_18 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec76579_1811_1g1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec76579_1811_1g1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g1_3

@[reducible] noncomputable def ec76579_1811_1g1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec76579_1811_1g1_22 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec76579_1811_1g1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1811_1g1_2

@[reducible] noncomputable def ec76579_1811_1g1_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec76579_1811_1g1_36 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_18 p)

@[reducible] noncomputable def ec76579_1811_1g1_38 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_17 p)

@[reducible] noncomputable def ec76579_1811_1g1_40 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec76579_1811_1g1_41 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_22 p)

@[reducible] noncomputable def ec76579_1811_1g1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_15

@[reducible] noncomputable def ec76579_1811_1g1_43 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec76579_1811_1g1_46 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_7 (ec76579_1811_1g1_17 p)

@[reducible] noncomputable def ec76579_1811_1g1_48 :
    Real :=
  ec76579_1811_1g1_0 ec76579_1811_1g1_21

@[reducible] noncomputable def ec76579_1811_1g1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec76579_1811_1g1_50 :
    Real :=
  ec76579_1811_1g1_0 ec76579_1811_1g1_16

@[reducible] noncomputable def ec76579_1811_1g1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) (nat_lit 1) ec76579_1811_1g1_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29193584))

@[reducible] noncomputable def ec76579_1811_1g1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_42

@[reducible] noncomputable def ec76579_1811_1g1_59 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec76579_1811_1g1_17 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec76579_1811_1g1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_1811_1g1_48

@[reducible] noncomputable def ec76579_1811_1g1_61 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_46 p)

@[reducible] noncomputable def ec76579_1811_1g1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_54

@[reducible] noncomputable def ec76579_1811_1g1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec76579_1811_1g1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec76579_1811_1g1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_63

@[reducible] noncomputable def ec76579_1811_1g1_68 :
    Real → Real :=
  ec76579_1811_1g1_43 ec76579_1811_1g1_31

@[reducible] noncomputable def ec76579_1811_1g1_69 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_40 ec76579_1811_1g1_16 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec76579_1811_1g1_70 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec76579_1811_1g1_31

@[reducible] noncomputable def ec76579_1811_1g1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_67

@[reducible] noncomputable def ec76579_1811_1g1_73 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (ec76579_1811_1g1_69 p)

@[reducible] noncomputable def ec76579_1811_1g1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_71

@[reducible] noncomputable def ec76579_1811_1g1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_1 ec76579_1811_1g1_13 ec76579_1811_1g1_53

@[reducible] noncomputable def ec76579_1811_1g1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_74

@[reducible] noncomputable def ec76579_1811_1g1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec76579_1811_1g1_19

@[reducible] noncomputable def ec76579_1811_1g1_82 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_73 p)

@[reducible] noncomputable def ec76579_1811_1g1_83 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_70 (ec76579_1811_1g1_17 p)

@[reducible] noncomputable def ec76579_1811_1g1_84 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_43 ec76579_1811_1g1_50 (ec76579_1811_1g1_22 p)

@[reducible] noncomputable def ec76579_1811_1g1_85 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_43 ec76579_1811_1g1_49 (ec76579_1811_1g1_17 p)

@[reducible] noncomputable def ec76579_1811_1g1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_77

@[reducible] noncomputable def ec76579_1811_1g1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec76579_1811_1g1_88 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_68 (ec76579_1811_1g1_46 p)

@[reducible] noncomputable def ec76579_1811_1g1_89 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_84 p)

@[reducible] noncomputable def ec76579_1811_1g1_90 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (ec76579_1811_1g1_81 p)

@[reducible] noncomputable def ec76579_1811_1g1_91 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec76579_1811_1g1_18 p) ec76579_1811_1g1_19

@[reducible] noncomputable def ec76579_1811_1g1_92 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_85 p)

@[reducible] noncomputable def ec76579_1811_1g1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_86

@[reducible] noncomputable def ec76579_1811_1g1_94 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_88 p)

@[reducible] noncomputable def ec76579_1811_1g1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1811_1g1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec76579_1811_1g1_2 ec76579_1811_1g1_48 ec76579_1811_1g1_64

@[reducible] noncomputable def ec76579_1811_1g1_96 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_90 p)

@[reducible] noncomputable def ec76579_1811_1g1_97 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_91 p)

@[reducible] noncomputable def ec76579_1811_1g1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_93

@[reducible] noncomputable def ec76579_1811_1g1_100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_0 (ec76579_1811_1g1_40 (ec76579_1811_1g1_69 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))

@[reducible] noncomputable def ec76579_1811_1g1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_98

@[reducible] noncomputable def ec76579_1811_1g1_102 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_100 p)

@[reducible] noncomputable def ec76579_1811_1g1_103 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_43 (ec76579_1811_1g1_73 p) (ec76579_1811_1g1_18 p)

@[reducible] noncomputable def ec76579_1811_1g1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_101

@[reducible] noncomputable def ec76579_1811_1g1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_15 ec76579_1811_1g1_31 ec76579_1811_1g1_76

@[reducible] noncomputable def ec76579_1811_1g1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec76579_1811_1g1_23 ec76579_1811_1g1_95

@[reducible] noncomputable def ec76579_1811_1g1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_104

@[reducible] noncomputable def ec76579_1811_1g1_111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_103 p)

@[reducible] noncomputable def ec76579_1811_1g1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_110

@[reducible] noncomputable def ec76579_1811_1g1_113 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76579_1811_1g1_3 (ec76579_1811_1g1_85 p) (ec76579_1811_1g1_59 p)

@[reducible] noncomputable def ec76579_1811_1g1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_112

@[reducible] noncomputable def ec76579_1811_1g1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_114

@[reducible] noncomputable def ec76579_1811_1g1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_115

@[reducible] noncomputable def ec76579_1811_1g1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_116

@[reducible] noncomputable def ec76579_1811_1g1_121 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76579_1811_1g1_20 (ec76579_1811_1g1_113 p)

@[reducible] noncomputable def ec76579_1811_1g1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_117

@[reducible] noncomputable def ec76579_1811_1g1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_42 ec76579_1811_1g1_10 ec76579_1811_1g1_105

@[reducible] noncomputable def ec76579_1811_1g1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_122

@[reducible] noncomputable def ec76579_1811_1g1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_124

@[reducible] noncomputable def ec76579_1811_1g1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_125

@[reducible] noncomputable def ec76579_1811_1g1_134 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_43 (ec76579_1811_1g1_85 p) (ec76579_1811_1g1_100 p)

@[reducible] noncomputable def ec76579_1811_1g1_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_134 p)

@[reducible] noncomputable def ec76579_1811_1g1_143 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_7 (ec76579_1811_1g1_134 p)

@[reducible] noncomputable def ec76579_1811_1g1_147 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_143 p)

@[reducible] noncomputable def ec76579_1811_1g1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_70 (ec76579_1811_1g1_134 p)

@[reducible] noncomputable def ec76579_1811_1g1_166 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g1_68 (ec76579_1811_1g1_143 p)

@[reducible] noncomputable def ec76579_1811_1g1_167 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g1_166 p)

@[reducible] noncomputable def ec76579_1811_1g1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_54 ec76579_1811_1g1_87 ec76579_1811_1g1_123

@[reducible] noncomputable def ec76579_1811_1g1_202 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_63 (ec76579_1811_1g1_89 p) ec76579_1811_1g1_175

@[reducible] noncomputable def ec76579_1811_1g1_214 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_67 (ec76579_1811_1g1_41 p) (ec76579_1811_1g1_202 p)

@[reducible] noncomputable def ec76579_1811_1g1_242 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_71 (ec76579_1811_1g1_97 p) (ec76579_1811_1g1_214 p)

@[reducible] noncomputable def ec76579_1811_1g1_249 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_74 (ec76579_1811_1g1_36 p) (ec76579_1811_1g1_242 p)

@[reducible] noncomputable def ec76579_1811_1g1_255 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_77) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_77 (ec76579_1811_1g1_61 p) (ec76579_1811_1g1_249 p)

@[reducible] noncomputable def ec76579_1811_1g1_260 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_86 ec76579_1811_1g1_12 (ec76579_1811_1g1_255 p)

@[reducible] noncomputable def ec76579_1811_1g1_264 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_93 (ec76579_1811_1g1_38 p) (ec76579_1811_1g1_260 p)

@[reducible] noncomputable def ec76579_1811_1g1_268 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_98) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_98 ec76579_1811_1g1_60 (ec76579_1811_1g1_264 p)

@[reducible] noncomputable def ec76579_1811_1g1_274 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_101 (ec76579_1811_1g1_147 p) (ec76579_1811_1g1_268 p)

@[reducible] noncomputable def ec76579_1811_1g1_277 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_104) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_104 (ec76579_1811_1g1_96 p) (ec76579_1811_1g1_274 p)

@[reducible] noncomputable def ec76579_1811_1g1_281 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_110 (ec76579_1811_1g1_136 p) (ec76579_1811_1g1_277 p)

@[reducible] noncomputable def ec76579_1811_1g1_283 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_112) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_112 (ec76579_1811_1g1_94 p) (ec76579_1811_1g1_281 p)

@[reducible] noncomputable def ec76579_1811_1g1_284 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_114 (ec76579_1811_1g1_92 p) (ec76579_1811_1g1_283 p)

@[reducible] noncomputable def ec76579_1811_1g1_285 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_115 (ec76579_1811_1g1_167 p) (ec76579_1811_1g1_284 p)

@[reducible] noncomputable def ec76579_1811_1g1_287 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_116 (ec76579_1811_1g1_102 p) (ec76579_1811_1g1_285 p)

@[reducible] noncomputable def ec76579_1811_1g1_292 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_117 ec76579_1811_1g1_14 (ec76579_1811_1g1_287 p)

@[reducible] noncomputable def ec76579_1811_1g1_293 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_122 ec76579_1811_1g1_9 (ec76579_1811_1g1_292 p)

@[reducible] noncomputable def ec76579_1811_1g1_296 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_124 (ec76579_1811_1g1_111 p) (ec76579_1811_1g1_293 p)

@[reducible] noncomputable def ec76579_1811_1g1_297 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29193584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29193584) ec76579_1811_1g1_125) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29193584) ec76579_1811_1g1_125 (ec76579_1811_1g1_82 p) (ec76579_1811_1g1_296 p)

@[reducible] noncomputable def ec76579_1811_1g1_299 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29193584) ec76579_1811_1g1_126 (ec76579_1811_1g1_297 p)

@[reducible] noncomputable def ec76579_1811_1g2_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec76579_1811_1g2_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec76579_1811_1g2_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g2_5

@[reducible] noncomputable def ec76579_1811_1g2_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_1811_1g2_0

@[reducible] noncomputable def ec76579_1811_1g2_17 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec76579_1811_1g2_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec76579_1811_1g2_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec76579_1811_1g2_20 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec76579_1811_1g2_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec76579_1811_1g2_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g2_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76579_1811_1g2_5

@[reducible] noncomputable def ec76579_1811_1g2_22 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec76579_1811_1g2_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec76579_1811_1g2_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_2

@[reducible] noncomputable def ec76579_1811_1g2_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1811_1g2_4

@[reducible] noncomputable def ec76579_1811_1g2_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec76579_1811_1g2_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec76579_1811_1g2_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76579_1811_1g2_15

@[reducible] noncomputable def ec76579_1811_1g2_43 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_17 p)

@[reducible] noncomputable def ec76579_1811_1g2_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec76579_1811_1g2_46 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_22 p)

@[reducible] noncomputable def ec76579_1811_1g2_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_24

@[reducible] noncomputable def ec76579_1811_1g2_54 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec76579_1811_1g2_56 :
    Real :=
  ec76579_1811_1g2_1 ec76579_1811_1g2_23

@[reducible] noncomputable def ec76579_1811_1g2_57 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_1811_1g2_46 p)

@[reducible] noncomputable def ec76579_1811_1g2_58 :
    Real :=
  ec76579_1811_1g2_1 ec76579_1811_1g2_19

@[reducible] noncomputable def ec76579_1811_1g2_59 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec76579_1811_1g2_65 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec76579_1811_1g2_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_49

@[reducible] noncomputable def ec76579_1811_1g2_72 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_3 (ec76579_1811_1g2_22 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec76579_1811_1g2_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec76579_1811_1g2_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec76579_1811_1g2_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_71

@[reducible] noncomputable def ec76579_1811_1g2_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) (nat_lit 1) ec76579_1811_1g2_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18064))

@[reducible] noncomputable def ec76579_1811_1g2_84 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 (ec76579_1811_1g2_17 p)

@[reducible] noncomputable def ec76579_1811_1g2_85 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 (ec76579_1811_1g2_22 p)

@[reducible] noncomputable def ec76579_1811_1g2_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_74

@[reducible] noncomputable def ec76579_1811_1g2_88 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_54 ec76579_1811_1g2_19 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec76579_1811_1g2_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_86

@[reducible] noncomputable def ec76579_1811_1g2_91 :
    Real → Real :=
  ec76579_1811_1g2_44 ec76579_1811_1g2_59

@[reducible] noncomputable def ec76579_1811_1g2_92 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p (ec76579_1811_1g2_17 p)

@[reducible] noncomputable def ec76579_1811_1g2_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_90

@[reducible] noncomputable def ec76579_1811_1g2_95 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (ec76579_1811_1g2_88 p)

@[reducible] noncomputable def ec76579_1811_1g2_97 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_84 p ec76579_1811_1g2_28

@[reducible] noncomputable def ec76579_1811_1g2_98 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p ec76579_1811_1g2_28

@[reducible] noncomputable def ec76579_1811_1g2_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_93

@[reducible] noncomputable def ec76579_1811_1g2_104 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec76579_1811_1g2_18

@[reducible] noncomputable def ec76579_1811_1g2_105 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_92 p)

@[reducible] noncomputable def ec76579_1811_1g2_107 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_91 (ec76579_1811_1g2_22 p)

@[reducible] noncomputable def ec76579_1811_1g2_108 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 ec76579_1811_1g2_58 (ec76579_1811_1g2_20 p)

@[reducible] noncomputable def ec76579_1811_1g2_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_103

@[reducible] noncomputable def ec76579_1811_1g2_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec76579_1811_1g2_111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_107 p)

@[reducible] noncomputable def ec76579_1811_1g2_112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec76579_1811_1g2_17 p) ec76579_1811_1g2_18

@[reducible] noncomputable def ec76579_1811_1g2_113 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (ec76579_1811_1g2_104 p)

@[reducible] noncomputable def ec76579_1811_1g2_114 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_108 p)

@[reducible] noncomputable def ec76579_1811_1g2_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_109

@[reducible] noncomputable def ec76579_1811_1g2_116 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_54 (ec76579_1811_1g2_88 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec76579_1811_1g2_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec76579_1811_1g2_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec76579_1811_1g2_4 ec76579_1811_1g2_56 ec76579_1811_1g2_73

@[reducible] noncomputable def ec76579_1811_1g2_118 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 (ec76579_1811_1g2_92 p)

@[reducible] noncomputable def ec76579_1811_1g2_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 (ec76579_1811_1g2_95 p)

@[reducible] noncomputable def ec76579_1811_1g2_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_115

@[reducible] noncomputable def ec76579_1811_1g2_121 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec76579_1811_1g2_108 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec76579_1811_1g2_122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_1 (ec76579_1811_1g2_116 p)

@[reducible] noncomputable def ec76579_1811_1g2_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_120

@[reducible] noncomputable def ec76579_1811_1g2_125 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_122 p)

@[reducible] noncomputable def ec76579_1811_1g2_126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_119 p (ec76579_1811_1g2_17 p)

@[reducible] noncomputable def ec76579_1811_1g2_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_123

@[reducible] noncomputable def ec76579_1811_1g2_128 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_119 p ec76579_1811_1g2_28

@[reducible] noncomputable def ec76579_1811_1g2_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p (ec76579_1811_1g2_97 p)

@[reducible] noncomputable def ec76579_1811_1g2_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec76579_1811_1g2_25 ec76579_1811_1g2_117

@[reducible] noncomputable def ec76579_1811_1g2_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_127

@[reducible] noncomputable def ec76579_1811_1g2_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_126 p)

@[reducible] noncomputable def ec76579_1811_1g2_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_84 p (ec76579_1811_1g2_108 p)

@[reducible] noncomputable def ec76579_1811_1g2_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_133

@[reducible] noncomputable def ec76579_1811_1g2_140 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_136 p)

@[reducible] noncomputable def ec76579_1811_1g2_141 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76579_1811_1g2_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76579_1811_1g2_0 (ec76579_1811_1g2_20 p) (ec76579_1811_1g2_121 p)

@[reducible] noncomputable def ec76579_1811_1g2_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_137

@[reducible] noncomputable def ec76579_1811_1g2_143 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g2_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_21 (ec76579_1811_1g2_107 p) (ec76579_1811_1g2_72 p)

@[reducible] noncomputable def ec76579_1811_1g2_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_142

@[reducible] noncomputable def ec76579_1811_1g2_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p (ec76579_1811_1g2_122 p)

@[reducible] noncomputable def ec76579_1811_1g2_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_144

@[reducible] noncomputable def ec76579_1811_1g2_148 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_145 p)

@[reducible] noncomputable def ec76579_1811_1g2_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_146

@[reducible] noncomputable def ec76579_1811_1g2_152 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p (ec76579_1811_1g2_126 p)

@[reducible] noncomputable def ec76579_1811_1g2_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_8 (ec76579_1811_1g2_145 p)

@[reducible] noncomputable def ec76579_1811_1g2_158 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_39 (ec76579_1811_1g2_143 p)

@[reducible] noncomputable def ec76579_1811_1g2_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76579_1811_1g2_16 (ec76579_1811_1g2_141 p)

@[reducible] noncomputable def ec76579_1811_1g2_160 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_84 p (ec76579_1811_1g2_128 p)

@[reducible] noncomputable def ec76579_1811_1g2_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_152 p)

@[reducible] noncomputable def ec76579_1811_1g2_164 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_153 p)

@[reducible] noncomputable def ec76579_1811_1g2_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_151

@[reducible] noncomputable def ec76579_1811_1g2_168 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_118 p (ec76579_1811_1g2_108 p)

@[reducible] noncomputable def ec76579_1811_1g2_171 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_168 p)

@[reducible] noncomputable def ec76579_1811_1g2_174 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_2 (ec76579_1811_1g2_135 p) ec76579_1811_1g2_79

@[reducible] noncomputable def ec76579_1811_1g2_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 (ec76579_1811_1g2_107 p) (ec76579_1811_1g2_122 p)

@[reducible] noncomputable def ec76579_1811_1g2_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_85 p (ec76579_1811_1g2_160 p)

@[reducible] noncomputable def ec76579_1811_1g2_189 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_185 p)

@[reducible] noncomputable def ec76579_1811_1g2_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_65 ec76579_1811_1g2_59 (ec76579_1811_1g2_145 p)

@[reducible] noncomputable def ec76579_1811_1g2_195 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_8 (ec76579_1811_1g2_185 p)

@[reducible] noncomputable def ec76579_1811_1g2_196 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_91 (ec76579_1811_1g2_153 p)

@[reducible] noncomputable def ec76579_1811_1g2_199 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_24 ec76579_1811_1g2_13 (ec76579_1811_1g2_174 p)

@[reducible] noncomputable def ec76579_1811_1g2_200 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_195 p)

@[reducible] noncomputable def ec76579_1811_1g2_201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_196 p)

@[reducible] noncomputable def ec76579_1811_1g2_206 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_3 (ec76579_1811_1g2_196 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec76579_1811_1g2_213 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_65 ec76579_1811_1g2_28 (ec76579_1811_1g2_185 p)

@[reducible] noncomputable def ec76579_1811_1g2_216 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_44 ec76579_1811_1g2_28 (ec76579_1811_1g2_195 p)

@[reducible] noncomputable def ec76579_1811_1g2_217 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_1811_1g2_216 p)

@[reducible] noncomputable def ec76579_1811_1g2_235 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_49 ec76579_1811_1g2_110 (ec76579_1811_1g2_199 p)

@[reducible] noncomputable def ec76579_1811_1g2_240 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_71 ec76579_1811_1g2_12 (ec76579_1811_1g2_235 p)

@[reducible] noncomputable def ec76579_1811_1g2_244 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76579_1811_1g2_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_21 (ec76579_1811_1g2_153 p) (ec76579_1811_1g2_206 p)

@[reducible] noncomputable def ec76579_1811_1g2_248 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_1811_1g2_39 (ec76579_1811_1g2_244 p)

@[reducible] noncomputable def ec76579_1811_1g2_274 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_74 (ec76579_1811_1g2_163 p) (ec76579_1811_1g2_240 p)

@[reducible] noncomputable def ec76579_1811_1g2_286 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_86 (ec76579_1811_1g2_140 p) (ec76579_1811_1g2_274 p)

@[reducible] noncomputable def ec76579_1811_1g2_296 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_90 (ec76579_1811_1g2_114 p) (ec76579_1811_1g2_286 p)

@[reducible] noncomputable def ec76579_1811_1g2_301 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_93 (ec76579_1811_1g2_171 p) (ec76579_1811_1g2_296 p)

@[reducible] noncomputable def ec76579_1811_1g2_304 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_103 (ec76579_1811_1g2_105 p) (ec76579_1811_1g2_301 p)

@[reducible] noncomputable def ec76579_1811_1g2_306 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_109 (ec76579_1811_1g2_43 p) (ec76579_1811_1g2_304 p)

@[reducible] noncomputable def ec76579_1811_1g2_310 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_115 (ec76579_1811_1g2_164 p) (ec76579_1811_1g2_306 p)

@[reducible] noncomputable def ec76579_1811_1g2_314 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_120 (ec76579_1811_1g2_148 p) (ec76579_1811_1g2_310 p)

@[reducible] noncomputable def ec76579_1811_1g2_315 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_123 (ec76579_1811_1g2_200 p) (ec76579_1811_1g2_314 p)

@[reducible] noncomputable def ec76579_1811_1g2_317 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_127 (ec76579_1811_1g2_189 p) (ec76579_1811_1g2_315 p)

@[reducible] noncomputable def ec76579_1811_1g2_320 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_133 (ec76579_1811_1g2_46 p) (ec76579_1811_1g2_317 p)

@[reducible] noncomputable def ec76579_1811_1g2_321 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_137 (ec76579_1811_1g2_201 p) (ec76579_1811_1g2_320 p)

@[reducible] noncomputable def ec76579_1811_1g2_323 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_142) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_142 (ec76579_1811_1g2_125 p) (ec76579_1811_1g2_321 p)

@[reducible] noncomputable def ec76579_1811_1g2_325 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_144) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_144 (ec76579_1811_1g2_217 p) (ec76579_1811_1g2_323 p)

@[reducible] noncomputable def ec76579_1811_1g2_327 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_146) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_146 (ec76579_1811_1g2_111 p) (ec76579_1811_1g2_325 p)

@[reducible] noncomputable def ec76579_1811_1g2_328 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) ec76579_1811_1g2_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) ec76579_1811_1g2_151 ec76579_1811_1g2_14 (ec76579_1811_1g2_327 p)

@[reducible] noncomputable def ec76579_1811_1g2_329 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec76579_1811_1g2_165 (ec76579_1811_1g2_328 p)

/-- Sector geometry for a packet (fields of `Pitch` relevant to the angular estimates). -/
structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw

namespace Frame

variable {p} (c : Frame p)

/-- Slope gap between sectors for the bit and for the anchor. -/
def gap : ℝ := c.Iy.lo - c.Ix.hi

@[reducible] noncomputable def ec76579_4939_1_14 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec76579_4939_1_22 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.gap p c

@[reducible] noncomputable def ec76579_4939_1_24 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.hi (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c)

@[reducible] noncomputable def ec76579_4939_1_26 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec76579_4939_1_29 :
    Real → Real :=
  @abs Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec76579_4939_1_33 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_4939_1_14 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec76579_4939_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec76579_4939_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec76579_4939_1_39 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_26 p)

@[reducible] noncomputable def ec76579_4939_1_47 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_22 p c)

@[reducible] noncomputable def ec76579_4939_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec76579_4939_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec76579_4939_1_60 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_24 p c)

@[reducible] noncomputable def ec76579_4939_1_61 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_14 (ec76579_4939_1_22 p c)

@[reducible] noncomputable def ec76579_4939_1_65 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec76579_4939_1_26 p)

@[reducible] noncomputable def ec76579_4939_1_67 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_47 p c)

@[reducible] noncomputable def ec76579_4939_1_84 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec76579_4939_1_90 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_33 p)

@[reducible] noncomputable def ec76579_4939_1_91 :
    (x : Nat) → [self : OfNat (Fin ec76579_4939_1_35) x] → Fin ec76579_4939_1_35 :=
  @OfNat.ofNat (Fin ec76579_4939_1_35)

@[reducible] noncomputable def ec76579_4939_1_102 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_61 p c)

@[reducible] noncomputable def ec76579_4939_1_106 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_29 (ec76579_4939_1_24 p c)

@[reducible] noncomputable def ec76579_4939_1_133 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76579_4939_1_102 p c)

@[reducible] noncomputable def ec76579_4939_1_134 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_106 p c)

@[reducible] noncomputable def ec76579_4939_1_159 :
    ENNReal :=
  @OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)

@[reducible] noncomputable def ec76579_4939_1_165 :
    {i : Nat} → OfNat (Fin ec76579_4939_1_35) i :=
  @Fin.instOfNat ec76579_4939_1_35 (@Nat.instNeZeroSucc ec76579_4939_1_50)

@[reducible] noncomputable def ec76579_4939_1_171 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_84 (ec76579_4939_1_61 p c)

@[reducible] noncomputable def ec76579_4939_1_207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec76579_4939_1_84 ec76579_4939_1_54 (ec76579_4939_1_33 p)

@[reducible] noncomputable def ec76579_4939_1_213 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37

@[reducible] noncomputable def ec76579_4939_1_219 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ ec76579_4939_1_171 p c ec76579_4939_1_54

@[reducible] noncomputable def ec76579_4939_1_225 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_207 p)

@[reducible] noncomputable def ec76579_4939_1_226 :
    Fin ec76579_4939_1_35 :=
  @ec76579_4939_1_91 (nat_lit 1) (@ec76579_4939_1_165 (nat_lit 1))

@[reducible] noncomputable def ec76579_4939_1_236 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_213 p)

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Aperture
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Aperture for reading digits

Definitions from "Precision and the read profile". Write the slopes
conditions without division.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/-- Aperture Ω. -/
def aperture : Set Plane :=
  {P | 0 < P 0 ∧ 2 * P 0 ≤ P 1 ∧ P 1 ≤ 3 * P 0}

/-- Widened aperture Ω⁺. -/
def aperturePlus : Set Plane :=
  {P | 0 < P 0 ∧ 1.9 * P 0 ≤ P 1 ∧ P 1 ≤ 3.1 * P 0}

/-- Constraints (a:F) on an already nonnegative read profile. -/
structure ApertureProfile (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  eqOn {P : Plane} : P ∈ aperture → F P = P 0
  outside {P : Plane} : P ∉ aperturePlus → F P = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_EulerFactors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Corollary 1.2: strip divisors of Hecke and Artin L-functions

These statements include
existence of the meromorphic continuations to ℂ, with the Euler products
at Re s > 1 (taken to define the L-functions there). We formulate the
results also with any finite set of factors omitted.

* `HeckeCriticalStrip`: For all finite-order Hecke characters over any number
  field, every zero of the Hecke L-function in the open critical strip
  is on the critical line. We use the idèlic definition: continuous
  characters on the idèles trivial on the principal idèles.
* `ArtinCriticalStrip`: For every finite-dimensional complex representation
  of the Galois group of a finite Galois extension of number fields,
  every zero **or pole** of the Artin L-function in the open critical
  strip is on the critical line.

We work with meromorphic functions in normal form (value 0 assigned
at poles; true value at removable singularities). This way we have
uniqueness as functions. We express the conclusion directly: analytic
and nonzero at all off-line points in the strip.

All number fields and representations in universe `Type`, as for the
critical-line statement `CriticalLine`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-! ## Hecke -/

/-! ## Artin -/

/-- Artin part of Corollary 1.2. -/
def ArtinCriticalStrip : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧ RegularOffCriticalLine L

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Filter Topology

/-- An open-kernel representation. -/
structure Artin (k G : Type) [Field k] [Group G] [TopologicalSpace G] where
  V : Type
  [add : AddCommGroup V]
  [module : Module k V]
  [finite : Module.Finite k V]
  ρ : Representation k G V
  isOpen_ker : IsOpen (ρ.ker : Set G)

namespace Artin

attribute [instance] add module finite

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  (A B : Artin k G)

def dim : ℕ := Module.finrank k A.V
def character : G → k := A.ρ.character

abbrev Irred : Prop := IsIrreducible A.ρ

@[simp] theorem character_one : A.character 1 = A.dim := A.ρ.char_one

theorem eventually_one : ∀ᶠ g in 𝓝 1, A.ρ g = 1 :=
  A.isOpen_ker.mem_nhds (A.ρ.ker.one_mem)

@[implicit_reducible]
def comp (f : H →* G) (hf : Continuous f) : Artin k H where
  V := A.V
  ρ := A.ρ.comp f
  isOpen_ker := A.isOpen_ker.preimage hf

@[simp] theorem character_comp (f : H →* G) (hf : Continuous f) (h : H) :
    (A.comp f hf).character h = A.character (f h) := rfl

@[implicit_reducible]
def restrict (S : Subgroup G) : Artin k S :=
  A.comp S.subtype continuous_subtype_val

@[simp] theorem character_restrict (S : Subgroup G) (g : S) :
    (A.restrict S).character g = A.character g := rfl

section constructors
variable [IsTopologicalGroup G]

@[implicit_reducible]
def prod : Artin k G where
  V := A.V × B.V
  ρ := A.ρ.prod B.ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one, B.eventually_one] with g hg hg'
    change (A.ρ g).prodMap (B.ρ g) = 1
    rw [hg,hg']
    rfl

@[simp] theorem character_prod : (A.prod B).character = A.character + B.character :=
  funext fun g => LinearMap.trace_prodMap' (A.ρ g) (B.ρ g)

@[implicit_reducible]
def dual : Artin k G where
  V := Module.Dual k A.V
  ρ := A.ρ.dual
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change A.ρ.dual g = 1
    have h : A.ρ g⁻¹ = 1 := A.ρ.ker.inv_mem hg
    rw [dual_apply, h]; rfl

@[simp] theorem character_dual (g : G) :
    A.dual.character g = A.character g⁻¹ := A.ρ.char_dual g

@[implicit_reducible]
def tensor : Artin k G where
  V := TensorProduct k A.V B.V
  ρ := A.ρ.tprod B.ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one, B.eventually_one] with g hg hg'
    change (A.ρ.tprod B.ρ) g = 1
    rw [Representation.tprod_apply, hg, hg', TensorProduct.map_one]

@[simp] theorem character_tensor :
    (A.tensor B).character = A.character * B.character :=
  char_tensor A.ρ B.ρ

end constructors

variable (k G) in
@[ext] structure Irr where
  character : G → k
  exists_rep : ∃ A : Artin k G, A.Irred ∧ A.character = character

namespace Irr

def rep (i : Irr k G) : Artin k G := i.exists_rep.choose

@[simp] theorem character_rep (i : Irr k G) :
    i.rep.character = i.character := i.exists_rep.choose_spec.2

end Irr

section
variable (f : G →* H)

/-- Evaluate at chosen coset representatives (inverted, since coindV uses right action). -/
def atReps : coindV f A.ρ →ₗ[k] ((H ⧸ f.range) → A.V) where
  toFun x t := x.val (t.out)⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace H] in
theorem atReps_injective : Function.Injective (A.atReps f) := by
  intro x y h
  apply Subtype.ext
  funext a
  let t : H ⧸ f.range := (a⁻¹ : H)
  obtain ⟨g,hg⟩ : a * t.out ∈ f.range := by
    simpa only [inv_inv] using (QuotientGroup.eq (a := a⁻¹)).mp t.out_eq.symm
  have e : a = f g * t.out⁻¹ := by rw [hg, mul_inv_cancel_right]
  have d : x.val (t.out)⁻¹ = y.val (t.out)⁻¹ := congrFun h t
  rw [e, x.prop, y.prop, d]

variable [IsTopologicalGroup H] [CompactSpace H]

theorem coind_isOpen_ker (hf : IsOpenMap f) :
    IsOpen ((Representation.coind f A.ρ).ker : Set H) := by
  have := f.range.quotient_finite_of_isOpen hf.isOpen_range
  have he : ∀ᶠ h in 𝓝 (1 : H), ∀ t : H ⧸ f.range, t.out⁻¹ * h * t.out ∈
      f '' (A.ρ.ker : Set G) := by
    apply eventually_all.mpr
    intro t
    exact ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
      ((hf _ A.isOpen_ker).mem_nhds ⟨1, A.ρ.ker.one_mem, by simp⟩)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [he] with h hh
  change Representation.coind f A.ρ h = 1
  refine LinearMap.ext fun x => A.atReps_injective f ?_
  funext t
  obtain ⟨g, hg, e⟩ := hh t
  change A.ρ g = 1 at hg
  change x.val (t.out⁻¹ * h) = x.val t.out⁻¹
  rw [show t.out⁻¹ * h = f g * t.out⁻¹ by rw [e, mul_inv_cancel_right], x.prop, hg]
  rfl

/-- Coinduction, in particular induction from open subgroups. -/
@[implicit_reducible]
def coind (hf : IsOpenMap f) : Artin k H where
  V := coindV f A.ρ
  finite := by
    have := f.range.quotient_finite_of_isOpen hf.isOpen_range
    exact Module.Finite.of_injective _ (A.atReps_injective f)
  ρ := Representation.coind f A.ρ
  isOpen_ker := A.coind_isOpen_ker f hf

end

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance instIsAlgClosureRatSubtypeComplexMemIntermediateFieldQbar : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

section Krull

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])

/-- Criterion for convergence (or continuity) into a Galois group. -/
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]

theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩

end Krull

/-! ### Global groups -/

/-- Absolute Galois group of the rationals, using `qbar`. -/
abbrev GQ := Gal(qbar/ℚ)

/-- Restriction to the algebraic numbers. -/
def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar

@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _

@[fun_prop]
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]

variable (K : IntermediateField ℚ ℂ)

/-- The algebraic part of a complex field. -/
def qPart : IntermediateField ℚ qbar := K.comap qbar.val

@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl

/-- Subgroup of the absolute Galois group fixing the algebraic numbers in `K`. -/
def GK : Subgroup GQ := (qPart K).fixingSubgroup

theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _

theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)

theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)

instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact

@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _

@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..

@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]

@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  simpa using qPart_map ⊥

@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]

@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)

@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K

/-- Inclusion into the algebraic numbers. -/
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)

@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl

/-- Identification with the algebraic part. -/
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl

instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩

@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x

variable (L : IntermediateField ℚ ℂ) [NumberField L]

@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩

end Finite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

/-- Residue field. -/
abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)

variable (p : ℕ) [Fact p.Prime]

/-- Fixed algebraic closure of the p-adics. -/
abbrev Qpbar := PadicAlgCl p

/-! ### Field instances -/

section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)

scoped instance instNormedAlgebraSubtypeMemIntermediateField_solutions : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y

end IntermediateField

-- Use the same algebra instance as `IntermediateField.algebra'`, rather than going
-- through `SubalgebraClass`, to limit instance diamonds.
scoped instance instNormedAlgebraSubtypeMemIntermediateFieldOfIsScalarTower_solutions {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop

theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

-- Prioritize over `Valued.integer.norm_coe_unit`, costly to try.
@[scoped simp high]
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit

theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩

theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm

theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-! ### Algebras on valuation rings -/

section Algebras
variable [NormedAlgebra K L]

theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']

instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)

@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl

@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl

end Algebras

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

/-- Identification of `ℤ_[p]` with `integers ℚ_[p]`.
They are definitionally equal, though not at instances transparency. -/
def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]

@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl

@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl

instance instAlgebraPadicIntSubtypeMemValuationSubringIntegers : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom

@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl

@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

/-- Residue field of `ℚ_[p]`. -/
def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField

@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end Padic

/-! ### Functoriality -/

/-- Restriction of isometric embeddings to rings of integers. -/
def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)

@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl

instance instIsLocalHomSubtypeMemValuationSubringIntegersRingHomMapInt (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)

/-- Induced map on residue fields. Use this rather than `algebraMap` to minimize
instance diamonds, especially if specializing to trivial extensions. -/
def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)

@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl

@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois action

The Krull-topological group `GQp p` acts continuously and isometrically on `Qpbar p`,
`ℂ_[p]` and their integer rings. We also define inertia, (geometric) Frobenius representatives,
the unramified part of `Qpbar p`, and the cyclotomic character.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped action instances; see also the header of
`Local.Basic`. For residue fields, combining the action by an element of a subgroup with
`ResidueField.residue_smul` may lead to an instance diamond that commutes definitionally,
but not at instances transparency; you may want to coerce to the ambient group first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

/-- Absolute Galois group of `ℚ_[p]`. -/
abbrev GQp := Gal(Qpbar p/ℚ_[p])

section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]

theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)

theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]

theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)

scoped instance instIsIsometricSMulAlgEquivOfIsAlgebraic_solutions [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩

end Spectral

/-! ### Isometric actions, completions -/

/-! ### Galois action -/

variable {p}

/-! ### Actions on integers and residue -/

section Integers

variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]

scoped instance instMulSemiringActionSubtypeMemValuationSubringIntegers : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)

@[scoped simp]
theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl

end Integers

/-! ### Inertia and Frobenius -/

variable (p) in
/-- The kernel of the residue action on the algebraic closure. -/
def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker

instance instNormalGQpInertia : (inertia p).Normal := by unfold inertia; infer_instance

/-- A lift of geometric Frobenius with respect to `q`: inverse acts by `x ↦ x ^ q`
on residue. -/
def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1

variable {g h : GQp p} {q r : ℕ}

/-! ### Completed intermediate fields -/

section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))

/-- Completion, realized inside `ℂ_[p]`. -/
def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }

theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)

scoped instance instNormedAlgebraSubtypeQpbarMemIntermediateFieldPadicPadicComplexCompleted : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1

@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl

end Completed

/-! ### G-stable intermediate fields -/

section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]

scoped instance instMulSemiringActionGQpSubtypeMemIntermediateFieldPadic : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield

@[scoped simp]
theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl

end Action

/-! ### Unramified extension -/

open IntermediateField

/-! ### Cyclotomic character -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local-global Galois theory: definitions

We encode *pointed* p-adic places of a number field inside `ℂ` via embeddings of
the full `qbar` into `Qpbar p`. The associated Frobenius elements are **geometric**
(inverse acts by a positive power on residue); we do not choose a distinguished one.

See also headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Restriction to qbar -/

section
variable (ι : qbar →+* Qpbar p)

/-- Restriction of the local Galois action to the algebraic numbers, via `ι`. -/
def resQ : GQp p →* GQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom qbar).comp (AlgEquiv.restrictScalarsHom ℚ)

@[simp]
theorem resQ_apply (g : GQp p) (x : qbar) : ι (resQ ι g x) = g (ι x) :=
  letI := ι.toAlgebra
  AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) qbar x

@[fun_prop]
theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]

/-! ### Global cyclotomic character -/

end

/-! ### Associated local fields and Galois groups -/

variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

/-- The extension of ℚ_[p] generated by the algebraic part of K, via the embedding ι.
For number fields this is the completion at that place. -/
def localField : IntermediateField ℚ_[p] (Qpbar p) :=
  adjoin ℚ_[p] (ι '' qPart K)

/-- Local Galois group, fixing the local field. -/
def localGal : Subgroup (GQp p) :=
  (GK K).comap (resQ ι)

/-- Local inertia subgroup. -/
def localInertia : Subgroup (GQp p) :=
  inertia p ⊓ localGal K ι

theorem mem_localGal {g : GQp p} :
    g ∈ localGal K ι ↔ resQ ι g ∈ GK K := Iff.rfl

@[simp]
theorem mem_localInertia {g : GQp p} :
    g ∈ localInertia K ι ↔ g ∈ inertia p ∧ g ∈ localGal K ι := Iff.rfl

/-- Restriction from the local Galois group. -/
def resK : localGal K ι →* GK K :=
  ((resQ ι).comp (localGal K ι).subtype).codRestrict (GK K) fun g => g.prop

@[simp]
theorem coe_resK (g : localGal K ι) : (resK K ι g : GQ) = resQ ι g := rfl

@[fun_prop]
theorem continuous_resK : Continuous (resK K ι) :=
  ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _

theorem emb_mem_localField (x : qbar) (hx : (x : ℂ) ∈ K) :
    ι x ∈ localField K ι :=
  subset_adjoin _ _ ⟨x, hx, rfl⟩

theorem localField_le {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x : qbar, (x : ℂ) ∈ K → ι x ∈ F := by
  rw [localField, adjoin_le_iff, Set.image_subset_iff]
  rfl

@[simp]
theorem fixingSubgroup_localField : (localField K ι).fixingSubgroup = localGal K ι := by
  apply le_antisymm
  · intro g hg
    refine (mem_localGal K ι).mpr ((mem_GK K).mpr fun x hx => ι.injective ?_)
    rw [resQ_apply]
    exact ((localField K ι).mem_fixingSubgroup_iff _).mp hg _ (emb_mem_localField K ι x hx)
  · rw [← IntermediateField.le_iff_le, localField_le]
    refine fun x hx => (mem_fixedField_iff ..).mpr fun g hg => ?_
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal K ι).mp hg) x hx]

@[simp]
theorem fixedField_localGal : fixedField (localGal K ι) = localField K ι := by
  rw [← fixingSubgroup_localField, InfiniteGalois.fixedField_fixingSubgroup]

theorem mem_localField {x : Qpbar p} :
    x ∈ localField K ι ↔ ∀ g ∈ localGal K ι, g x = x := by
  rw [← fixedField_localGal, mem_fixedField_iff]

@[simp]
theorem localGal_bot : localGal ⊥ ι = ⊤ := by simp [localGal]

section Finite
variable [NumberField K]

/-- Restrict ι to a number field. -/
def emb (ι : qbar →+* Qpbar p) : K →+* Qpbar p :=
  ι.comp (inclQbar K).toRingHom

@[simp]
theorem emb_apply (x : K) : emb K ι x = ι (inclQbar K x) := rfl

/-- Completion map. -/
def toLocal (ι : qbar →+* Qpbar p) : K →+* localField K ι :=
  (emb K ι).codRestrict _ fun x => emb_mem_localField K ι _ x.prop

@[simp]
theorem coe_toLocal (x : K) :
    (toLocal K ι x : Qpbar p) = ι (inclQbar K x) := rfl

end Finite

theorem isClosed_localField : IsClosed (localField K ι : Set (Qpbar p)) := by
  have : (localField K ι : Set (Qpbar p)) = ⋂ g ∈ localGal K ι, {x | g x = x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred, SetLike.mem_coe, mem_localField]
  rw [this]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id

theorem localField_eq_closure :
    (localField K ι : Set (Qpbar p)) = closure (ι '' qPart K) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (subset_adjoin _ _) (isClosed_localField K ι))
  let S := (qPart K).toSubfield.map ι
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] (Qpbar p) x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    exact S.le_topologicalClosure ⟨algebraMap ℚ qbar r, (qPart K).algebraMap_mem r, by simp⟩
  let T : IntermediateField ℚ_[p] (Qpbar p) :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  change localField K ι ≤ T
  exact adjoin_le_iff.mpr S.le_topologicalClosure

section
variable [NumberField K]

theorem localField_eq_closure_emb :
    (localField K ι : Set (Qpbar p)) = closure (Set.range (emb K ι)) := by
  rw [localField_eq_closure]
  congr 1
  exact Set.ext fun _ =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact ⟨_, x.prop, rfl⟩⟩

theorem denseRange_toLocal : DenseRange (toLocal K ι) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  change (x : Qpbar p) ∈ closure (Set.range (emb K ι))
  rw [← localField_eq_closure_emb]
  exact x.prop

variable (p) in
theorem emb_surjective : Function.Surjective (emb K (p := p)) := by
  intro f
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let j : qbar →ₐ[K] Qpbar p := IsAlgClosed.lift
  refine ⟨j.toRingHom, ?_⟩
  apply RingHom.ext
  exact j.commutes

end

/-! ### Residue cardinality and degree -/

abbrev localResCard (F : IntermediateField ℚ_[p] (Qpbar p)) : ℕ :=
  Nat.card (res F)

/-- Residue cardinality at the place (for number fields). -/
def resCard : ℕ :=
  localResCard (localField K ι)

/-! ### Frobenius -/

/-! ### Place relation -/

/-- The embeddings induce the same p-adic place on the algebraic part of K. -/
def SamePlace (ι' : qbar →+* Qpbar p) : Prop :=
  ∀ x : qbar, (x : ℂ) ∈ K → ‖ι x‖ = ‖ι' x‖

@[refl] theorem SamePlace.refl : SamePlace K ι ι := fun _ _ => rfl

variable {K L ι} {ι' ι'' : qbar →+* Qpbar p}

@[symm]
theorem SamePlace.symm (h : SamePlace K ι ι') :
    SamePlace K ι' ι := fun x hx => (h x hx).symm

/-! ### Topological Chebotarev interface -/

scoped instance instFactPrimeValNat_solutions (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_id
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

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance instNormedAlgebraRealCompletionInf : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))

@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x

@[simp] lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _

end Place.Infinity

/-- A chosen square root of -1. -/
@[ext] structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

section
omit i
variable {A B : Type*} [Field A] [Field B]

def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]

@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl

end

omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]

lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]

def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose

def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv

def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)

@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2

@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl

@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x

end RootI

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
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

lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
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

lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v

lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩

variable (v : FinPlace K)

lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩

lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩

lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩

lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

namespace FinPlace

variable (v : FinPlace K)

/-- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

end FinPlace

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)

lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))

/-- Map on completions when one place extends another. -/
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _

lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..

lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous

@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)

lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]

end Place

namespace PPlace

variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}

lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)

lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm

@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))

variable [Fact p.Prime]

def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x

@[simp] lemma map_id (v : PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Residue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue field of a completion -/

section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/-- Map on integers. -/
def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl

lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x

/-- Reduction to the residue field. -/
def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom

lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩

@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]

lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..

def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)

@[simp] lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Place
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The place of a p-adic embedding

Relates the completion, degree and residue field. Two embeddings have
the same place iff they are related by pre- and post-composition with Galois.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]

section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)

/-- Place of a number field at ι. -/
def pPlace : PPlace K p := PPlace.ofEmb (emb K ι)

/-- Place of a number field at ι. -/
def finPlace : FinPlace K := (pPlace K ι).val

@[simp]
theorem val_pPlace : (pPlace K ι).val = finPlace K ι := rfl

@[simp]
theorem resPrime_finPlace : ((finPlace K ι).resPrime : ℕ) = p :=
  (pPlace K ι).prop

@[simp]
theorem abv_finPlace (x : K) : (finPlace K ι).abv x = ‖emb K ι x‖ :=
  PPlace.abv_ofHom p (emb K ι) x

variable (p) in
theorem pPlace_surjective : Function.Surjective (pPlace K (p := p)) := by
  intro v
  obtain ⟨ι, h⟩ := emb_surjective _ _ v.embedding
  exact ⟨ι, by rw [pPlace, h, v.ofEmb_embedding]⟩

theorem exists_finPlace (v : FinPlace K) :
    ∃ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v := by
  obtain ⟨ι, h⟩ := pPlace_surjective K v.resPrime ⟨v, rfl⟩
  exact ⟨ι, congrArg Subtype.val h⟩

theorem ofHom_toLocal : PPlace.ofHom p (toLocal K ι) = pPlace K ι :=
  (PPlace.ofHom_eq_iff ..).mpr fun x => (abv_finPlace K ι x).symm

/-- The completion is the local field. -/
def completionEquiv : (pPlace K ι).place.Completion ≃ₐ[ℚ_[p]] localField K ι :=
  let f := (pPlace K ι).extension _ (ofHom_toLocal K ι)
  AlgEquiv.ofBijective f ⟨f.injective, fun x =>
    (denseRange_toLocal K ι).induction_on x
      (isometry_algHom f).isClosedEmbedding.isClosed_range
      fun _ => ⟨_, PPlace.extension_apply ..⟩⟩

@[simp]
theorem completionEquiv_apply (x : K) :
    completionEquiv K ι (algebraMap K _ x) = toLocal K ι x :=
  PPlace.extension_apply ..

end

/-! ### Invariance of local fields and groups under change of embedding -/

/-! ### Density of algebraic numbers -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Pointed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetW _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box.instNonemptySubtypeMemFinsetZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

def decompAt : Subgroup (GK K) := (resK K ι).range

def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)

/-- An arithmetic Frobenius, once existence of Frobenius is proved. -/
def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)

theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩

theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩

variable {K} [NumberField K] (v : FinPlace K)

/-- Fix a point over v. -/
def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose

@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec

abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)

abbrev arithFrob : GK K := arithFrobAt K (pointAt v)

end Arith

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Euler
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler polynomials of Artin representations

Reverse characteristic polynomial of arithmetic Frobenius acting on
invariants under inertia. And the local ranks used in P5.
See `Local.Pointed` for the choices; independence proved elsewhere.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Local

namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A : Artin k G) (U : Subgroup G)

abbrev invariants : Submodule k A.V := (A.restrict U).ρ.invariants

theorem mem_invariants {x : A.V} :
    x ∈ A.invariants U ↔ ∀ g ∈ U, A.ρ g x = x :=
  ⟨fun h g hg => h ⟨g,hg⟩, fun h g => h g g.prop⟩

/-- Action on U-invariants. -/
def onInvariants (g : G) (hg : g ∈ Subgroup.normalizer U) :
    Module.End k (A.invariants U) :=
  (A.ρ g).restrict (by
    intro x hx
    rw [mem_invariants] at hx ⊢
    intro u hu
    have huv := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
    calc
      _ = A.ρ (u*g) x := by rw [map_mul, Module.End.mul_apply]
      _ = A.ρ (g * (g⁻¹ * u * g)) x := by simp [← mul_assoc]
      _ = _ := by rw [map_mul, Module.End.mul_apply, hx _ huv])

/-- det(1-Xg | U-invariants). -/
def eulerWith (g : G) (hg : g ∈ Subgroup.normalizer U) : Polynomial k :=
  (A.onInvariants U g hg).charpoly.reverse

end

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k]
  (A : Artin k (GK K)) (v : FinPlace K)

def localPoly : Polynomial k :=
  A.eulerWith (inertiaGroup v) (arithFrob v)
    (decompAt_le_normalizer K _ (arithFrobAt_mem_decompAt K _))

end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Arch
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complex conjugations

We parametrize complex conjugations via all elements of GQ. Over
totally real fields, each belongs to GK. More generally it belongs
to GK exactly if the embedding of K is real.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped ComplexConjugate


/-- Standard complex conjugation on the algebraic numbers. -/
def conjQ : GQ :=
  galRes (Complex.conjAe.restrictScalars ℚ)

@[simp] theorem coe_conjQ (x : qbar) : (conjQ x : ℂ) = conj (x : ℂ) := by
  rw [conjQ, coe_galRes]
  rfl

@[simp] theorem conjQ_mul_self : conjQ * conjQ = 1 := by ext; simp

/-- Complex conjugation with respect to g, regarded as an embedding qbar → ℂ. -/
def archConj (g : GQ) : GQ :=
  g⁻¹ * conjQ * g

@[simp] theorem apply_archConj (g : GQ) (x : qbar) :
    g (archConj g x) = conjQ (g x) := by
  simp [archConj]

@[simp] theorem archConj_one : archConj 1 = conjQ := by simp [archConj]

@[simp] theorem archConj_mul_self (g : GQ) :
    archConj g * archConj g = 1 := by simp [archConj, mul_assoc, ← mul_assoc conjQ conjQ]

variable (K : IntermediateField ℚ ℂ) [NumberField K]

def archEmb (g : GQ) : K →+* ℂ :=
  (qbar.val.comp (g.toAlgHom.comp (inclQbar K))).toRingHom

theorem archConj_mem_GK_iff (g : GQ) :
    archConj g ∈ GK K ↔ ComplexEmbedding.IsReal (archEmb K g) := by
  rw [mem_GK_iff_incl, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  apply forall_congr'
  intro x
  rw [← g.injective.eq_iff, apply_archConj, Subtype.ext_iff, coe_conjQ]
  rfl

theorem archConj_mem_GK [IsTotallyReal K] (g : GQ) :
    archConj g ∈ GK K :=
  (archConj_mem_GK_iff K g).mpr (IsTotallyReal.complexEmbedding_isReal _)

variable [IsTotallyReal K]

/-- Complex conjugation over K, via g. -/
def archConjK (g : GQ) : GK K :=
  ⟨archConj g, archConj_mem_GK K g⟩

@[simp] theorem coe_archConjK (g : GQ) :
    (archConjK K g : GQ) = archConj g := rfl

@[simp] theorem archConjK_mul_self (g : GQ) :
    archConjK K g * archConjK K g = 1 :=
  Subtype.ext (archConj_mul_self g)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Char
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

/-- Character into `qbar` with open kernel. -/
structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)

/-- A (finite order, continuous) character of the absolute Galois group. -/
abbrev GalChar (K : IntermediateField ℚ ℂ) := Char (GK K)

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance instFunLikeSubtypeComplexMemIntermediateFieldRatQbar : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)

variable (χ : Char G)

@[simp] lemma coe_toMonoidHom : (χ.toMonoidHom : G → qbar) = χ := rfl

@[ext] lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h

/-- Character valued in units. -/
def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits

@[simp] lemma coe_toUnits (g : G) : (χ.toUnits g : qbar) = χ g := rfl

@[simp] lemma ker_toUnits : χ.toUnits.ker = χ.ker := by
  ext; simp [Units.ext_iff]

@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero

/-- Pull back a character along a continuous homomorphism. -/
def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf

@[simp] lemma comp_apply (f : H →* G) (hf : Continuous f) (g : H) :
    χ.comp f hf g = χ (f g) := rfl

variable [IsTopologicalGroup G]

lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]

lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker

@[fun_prop] lemma continuous : Continuous χ := χ.locallyConstant.continuous

instance instOne : One (Char G) := ⟨⟨1, by simp⟩⟩

instance instMul : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩

instance instInv : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩

omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl

instance instCommGroup : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..

/-- Evaluation at an element as a homomorphism on character group. -/
def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g

@[simp] lemma eval_apply (g : G) : eval g χ = χ g := rfl
@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..

@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Char G) (g : G) :
    (∏ i ∈ s, f i) g = ∏ i ∈ s, f i g := map_prod (eval g) ..

omit [IsTopologicalGroup G] in
/-- Galois action on values. -/
def twist (σ : GQ) : Char G where
  toMonoidHom := σ.toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    all_goals try with_reducible_and_instances rfl
    ext g
    change σ (χ g) = 1 ↔ _
    rw [← map_one σ, σ.injective.eq_iff]
    rfl

omit [IsTopologicalGroup G] in
@[simp] lemma twist_apply (σ : GQ) (g : G) : χ.twist σ g = σ (χ g) := rfl

omit [IsTopologicalGroup G] in
@[simp] lemma ker_twist (σ : GQ) : (χ.twist σ).ker = χ.ker := by
  ext; simp

omit [IsTopologicalGroup G] in
/-- Restriction to a subgroup. -/
def restrict (S : Subgroup G) : Char S :=
  χ.comp S.subtype continuous_subtype_val

omit [IsTopologicalGroup G] in
@[simp] lemma restrict_apply (S : Subgroup G) (g : S) : χ.restrict S g = χ g := rfl

end Char

namespace GalChar

variable {K L : IntermediateField ℚ ℂ}

/-- Restriction to an overfield's Galois group. -/
def baseChange (χ : GalChar K) (h : K ≤ L) : GalChar L :=
  χ.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

@[simp] lemma baseChange_apply (χ : GalChar K) (h : K ≤ L) (g : GK L) :
    χ.baseChange h g = χ (Subgroup.inclusion (GK_antitone h) g) := rfl

end GalChar

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Galois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation NumberField Arith

variable {k : Type} [Field k] {K L : IntermediateField ℚ ℂ}

theorem isOpenMap_inclusion_GK [NumberField L] (h : K ≤ L) :
    IsOpenMap (Subgroup.inclusion (GK_antitone h)) :=
  (isOpen_GK L).isOpenMap_subtype_val.subtype_mk _

namespace Artin

variable (A : Artin k (GK K))

/-- Restriction to larger field. -/
@[implicit_reducible] def res (h : K ≤ L) : Artin k (GK L) :=
  A.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

@[simp] theorem character_res (h : K ≤ L) (g : GK L) :
    (A.res h).character g = A.character (Subgroup.inclusion (GK_antitone h) g) := rfl

variable [NumberField K]

/-- Induction to smaller field. -/
@[implicit_reducible] def ind (h : L ≤ K) : Artin k (GK L) :=
  A.coind (Subgroup.inclusion (GK_antitone h)) (isOpenMap_inclusion_GK h)

end Artin

namespace Arith.CFT.Char

variable {G : Type} [Group G] [TopologicalSpace G] (χ : CFT.Char G)

/-- Corresponding one-dimensional representation. -/
@[implicit_reducible] def toArtin : Artin qbar G where
  V := qbar
  ρ := (algebraMap qbar (Module.End qbar qbar)).toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    all_goals try with_reducible_and_instances rfl
    ext
    simp

@[simp] theorem toArtin_dim : χ.toArtin.dim = 1 :=
  Module.finrank_self _

@[simp] theorem toArtin_ker : χ.toArtin.ρ.ker = χ.ker := by
  ext g
  change algebraMap qbar (Module.End qbar (↥qbar)) (χ g) = 1 ↔ χ g = 1
  simp

@[simp] theorem toArtin_character : χ.toArtin.character = χ := by
  funext g
  change LinearMap.trace qbar (↥qbar) (χ g • 1) = _
  simp

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Complex
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence


open Arith Local Set NumberField
open scoped Classical

namespace Artin

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K))

/-- Local Euler factor, inverted. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  (A.localPoly v).eval₂ qbar.val.toRingHom ((v.asIdeal.absNorm : ℂ) ^ (-s))

/-- The meromorphic continuation in normal form. -/
structure IsComplexL (L : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn L univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (A.eulerDen v s)⁻¹) (L s)

/-- Complex Artin L-function, omitting primes in S. -/
def complexL : ℂ → ℂ := Classical.epsilon (A.IsComplexL S)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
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

/-- Valuation ring at finite places; full field at infinity. -/
def subring : Subring v.Completion :=
  match v with
  | .fin w => (Local.integers (fin w).Completion).toSubring
  | .inf _ => ⊤

@[simp] lemma subring_inf (w : InfinitePlace K) : (inf w).subring = ⊤ := rfl

@[simp] lemma mem_subring_fin (w : FinPlace K) (x : (fin w).Completion) :
    x ∈ (fin w).subring ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma mem_subring (x : v.Completion) :
    x ∈ v.subring ↔ (¬v.IsInf → ‖x‖ ≤ 1) := by cases v <;> simp

lemma isOpen_subring : IsOpen (v.subring : Set v.Completion) := by
  cases v with
  | inf => exact isOpen_univ
  | fin => exact Local.isOpen_integers _

/-- Local units at finite places; full multiplicative group at infinity. -/
def subgroup : Subgroup v.Completionˣ :=
  v.subring.toSubmonoid.units

lemma mem_subgroup_subring (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (x : v.Completion) ∈ v.subring ∧
      ((x⁻¹ : v.Completionˣ) : v.Completion) ∈ v.subring := Iff.rfl

@[simp] lemma subgroup_inf (w : InfinitePlace K) : (inf w).subgroup = ⊤ := by
  ext; simp [mem_subgroup_subring]

@[simp] lemma mem_subgroup_fin (w : FinPlace K) (x : (fin w).Completionˣ) :
    x ∈ (fin w).subgroup ↔ ‖(x : (fin w).Completion)‖ = 1 := by
  rw [mem_subgroup_subring, mem_subring_fin, mem_subring_fin, Units.val_inv_eq_inv_val,
    norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero), le_antisymm_iff]

lemma isOpen_subgroup : IsOpen (v.subgroup : Set v.Completionˣ) :=
  (v.isOpen_subring.preimage Units.continuous_val).inter
    (v.isOpen_subring.preimage (Units.continuous_val.comp continuous_inv))

instance instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup : Fact (∀ v : Place K, IsOpen (v.subgroup : Set v.Completionˣ)) :=
  ⟨isOpen_subgroup⟩

end Place

variable (K) in
/-- Ring of adeles (all places). -/
abbrev Adele := Πʳ v : Place K, [v.Completion, v.subring]

variable (K) in
/-- Group of ideles (all places). -/
abbrev Idele := Πʳ v : Place K, [v.Completionˣ, v.subgroup]

namespace Adele

variable (v : Place K)

lemma ext {x y : Adele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

instance instAlgebra : Algebra K (Adele K) :=
  RingHom.toAlgebra
   { toFun := fun x => ⟨fun v => algebraMap _ _ x, by
       filter_upwards [Place.eventually_le_one x] with w hw
       exact (w.mem_subring _).mpr fun _ => by simpa using hw⟩
     map_zero' := ext fun v => map_zero (algebraMap K v.Completion)
     map_one' := ext fun v => map_one (algebraMap K v.Completion)
     map_mul' := fun x y => ext fun v => map_mul (algebraMap K v.Completion) x y
     map_add' := fun x y => ext fun v => map_add (algebraMap K v.Completion) x y }

@[simp] lemma algebraMap_apply (x : K) :
    algebraMap K (Adele K) x v = algebraMap K v.Completion x := rfl

def eval : Adele K →ₐ[K] v.Completion :=
  { RestrictedProduct.evalRingHom _ v with commutes' := algebraMap_apply v }

@[simp] lemma eval_apply (x : Adele K) : eval v x = x v := rfl

@[simp] lemma smul_apply (a : K) (x : Adele K) (w : Place K) :
    (a • x) w = a • x w := map_smul (eval w) a x

/-- Injection of the local field into the adeles, zero at all other places. -/
def single : v.Completion →+ Adele K where
  toFun := RestrictedProduct.single Place.subring v
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add _ _

@[simp] lemma single_same (x : v.Completion) : single v x v = x :=
  RestrictedProduct.single_eq_same _ _ _

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completion) :
    single v x w = 0 := RestrictedProduct.single_eq_of_ne _ _ h

end Adele

namespace Idele

variable (v : Place K)

def unitsEquiv : Idele K ≃* (Adele K)ˣ :=
  (RestrictedProduct.unitsEquiv Place.Completion (B := Place.subring (K := K))
    (𝓕 := cofinite)).symm

def toAdele : Idele K →* Adele K :=
  (Units.coeHom _).comp unitsEquiv.toMonoidHom

@[simp] lemma unitsEquiv_val (x : Idele K) : (unitsEquiv x : Adele K) = toAdele x := rfl

@[simp] lemma unitsEquiv_symm_apply (x : (Adele K)ˣ) :
    (unitsEquiv.symm x v : v.Completion) = (x : Adele K) v := rfl

@[simp] lemma toAdele_apply (x : Idele K) : toAdele x v = (x v : v.Completion) := rfl

def eval : Idele K →* v.Completionˣ :=
  RestrictedProduct.evalMonoidHom _ v

@[simp] lemma eval_apply (x : Idele K) : eval v x = x v := rfl

/-- Principal ideles. -/
def diag : Kˣ →* Idele K :=
  unitsEquiv.symm.toMonoidHom.comp (Units.map (algebraMap _ _).toMonoidHom)

@[simp] lemma diag_apply_val (x : Kˣ) :
    (diag x v : v.Completion) = algebraMap K v.Completion (x : K) := rfl

@[simp] lemma toAdele_diag (x : Kˣ) :
    toAdele (diag x) = algebraMap K (Adele K) (x : K) := rfl

/-- Injection of the local multiplicative group into the ideles. -/
def single : v.Completionˣ →* Idele K where
  toFun := RestrictedProduct.mulSingle Place.subgroup v
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' := RestrictedProduct.mulSingle_mul Place.subgroup v

@[simp] lemma single_same (x : v.Completionˣ) : single v x v = x :=
  RestrictedProduct.mulSingle_eq_same (G := fun v : Place K => v.Completionˣ) Place.subgroup v x

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completionˣ) :
    single v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (G :=
  fun v : Place K => v.Completionˣ) Place.subgroup x h

@[simp] lemma pow_apply (x : Idele K) (n : ℕ) (w : Place K) : (x ^ n) w = x w ^ n := rfl
@[simp] lemma zpow_apply (x : Idele K) (n : ℤ) (w : Place K) : (x ^ n) w = x w ^ n := rfl

end Idele

/-! ### Topology -/

namespace RProd

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}

open RestrictedProduct

lemma tendsto_iff (ha : ∀ i, IsOpen (A i))
    {α : Type*} {l : Filter α} {f : α → Πʳ i, [X i, A i]} {x : Πʳ i, [X i, A i]} :
    Tendsto f l (𝓝 x) ↔
      (∀ i, Tendsto (fun a => f a i) l (𝓝 (x i))) ∧
        ∃ S ∈ (cofinite : Filter ι), ∀ᶠ a in l, ∀ i ∈ S, f a i ∈ A i := by
  constructor
  · intro h
    refine ⟨fun i => ((continuous_eval i).tendsto x).comp h, {i | x i ∈ A i}, x.2, ?_⟩
    exact h ((isOpen_forall_imp_mem ha).mem_nhds (fun i h => h))
  · rintro ⟨hc, S, hs, hf⟩
    let T := S ∩ {i | x i ∈ A i}
    have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr (inter_mem hs x.2)
    let x' : Πʳ i, [X i, A i]_[𝓟 T] := ⟨x, fun _ hi => hi.2⟩
    let g (a : α) : Πʳ i, [X i, A i]_[𝓟 T] :=
      if h : ∀ i ∈ S, f a i ∈ A i then ⟨f a, fun i hi => h i hi.1⟩ else x'
    have he : inclusion X A ht ∘ g =ᶠ[l] f := by
      filter_upwards [hf] with a ha'
      dsimp only [Function.comp_apply, g]
      erw [dite_eq_left ha']
      rfl
    have hg : Tendsto g l (𝓝 x') := by
      rw [isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      exact (hc i).congr' (he.mono fun a e => DFunLike.congr_fun e.symm i)
    exact (((continuous_inclusion ht).tendsto x').comp hg).congr' he

end RProd

namespace Idele

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Idele K} {x : Idele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subgroup :=
  RProd.tendsto_iff Place.isOpen_subgroup

lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Idele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subgroup) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩

lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Relative
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.algebraMap_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Adele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Adele.smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Idele.diag_apply_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.eval_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.pow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_ne _root_.OAI.NumberTheory.Transcendence.Arith.Idele.single_same _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.toAdele_diag _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Arith.Idele.unitsEquiv_val _root_.OAI.NumberTheory.Transcendence.Arith.Idele.zpow_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.subgroup_inf _root_.OAI.NumberTheory.Transcendence.Arith.Place.subring_inf _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces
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

/-- Multiplicative group embedding into the completion. -/
def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom

@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl

end Place

namespace FinPlace
open Place
variable (v : FinPlace K)

/-- Normalized discrete valuation (positive for small elements). -/
def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose

lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec

lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]

@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]

@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]

lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩

def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose

@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Hecke
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_character _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_dim _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.toArtin_ker _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.completionEquiv_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixedField_localGal _root_.OAI.NumberTheory.Transcendence.Arith.Local.fixingSubgroup_localField _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.mem_localInertia _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.apply_archConj _root_.OAI.NumberTheory.Transcendence.Arith.archConjK_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.archConj_one _root_.OAI.NumberTheory.Transcendence.Arith.coe_archConjK _root_.OAI.NumberTheory.Transcendence.Arith.coe_conjQ _root_.OAI.NumberTheory.Transcendence.Arith.conjQ_mul_self _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.character_res
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Finite order Hecke character, in the language of ideles. -/
structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1

namespace Hecke

variable {K} (ψ : Hecke K)

lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)

@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl

@[ext] lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h

@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x

@[simp] lemma ne_zero (x : Idele K) : ψ x ≠ 0 := ψ.toChar.ne_zero x

instance instOne : One (Hecke K) := ⟨⟨1, by simp⟩⟩
instance instMul : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
instance instInv : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
instance instDiv : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
instance instPowNat : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance instPowInt : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance instCommGroup : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `toChar` as a multiplicative homomorphism. -/
def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _

@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma mul_apply (η : Hecke K) (x : Idele K) : (ψ * η) x = ψ x * η x := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma div_apply (η : Hecke K) (x : Idele K) : (ψ / η) x = ψ x / η x :=
  ψ.toChar.div_apply η.toChar x
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x
@[simp] lemma zpow_apply (n : ℤ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.zpow_apply n x

/-- Evaluation at an idele. -/
def eval (x : Idele K) : Hecke K →* qbar := (Char.eval x).comp toCharHom

@[simp] lemma eval_apply (x : Idele K) : eval x ψ = ψ x := rfl

@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Hecke K) (x : Idele K) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (eval x) ..

/-- Local character. -/
def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)

/-- Component map. -/
def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl

section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_mul :
    (ψ * η).component v = ψ.component v * η.component v := map_mul (componentHom v) ..
@[simp] lemma component_inv : (ψ⁻¹).component v = (ψ.component v)⁻¹ :=
  map_inv (componentHom v) ψ
@[simp] lemma component_div :
    (ψ / η).component v = ψ.component v / η.component v := map_div (componentHom v) ..
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
@[simp] lemma component_zpow (n : ℤ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_zpow (componentHom v) ..
end

open Place

/-- Unramified at a finite place, i.e. trivial on local units. -/
def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1

/-- Value on uniformizer when unramified; zero otherwise. -/
def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0

section
variable {ψ} {v : FinPlace K}

@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]

@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]

@[simp] lemma unramified_inv : (ψ⁻¹).Unramified v ↔ ψ.Unramified v := by simp [Unramified]

@[simp] lemma euler_inv : (ψ⁻¹).euler v = (ψ.euler v)⁻¹ := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

end

/-- Action on character values. -/
def twist (σ : GQ) : Hecke K where
  toChar := ψ.toChar.twist σ
  principal := by simp

@[simp] lemma twist_apply (σ : GQ) (x : Idele K) : ψ.twist σ x = σ (ψ x) := rfl

@[simp] lemma component_twist (σ : GQ) (v : Place K) :
    (ψ.twist σ).component v = (ψ.component v).twist σ := Char.ext fun _ => rfl

@[simp] lemma unramified_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).Unramified v ↔ ψ.Unramified v := by simp [Unramified]

@[simp] lemma euler_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).euler v = σ (ψ.euler v) := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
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

/-- No off-line strip divisor, for Artin L-functions. -/
def ArtinNonvanishing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ρ : Artin qbar (GK K))
    (S : Finset (FinPlace K)) (s : ℂ),
    0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → ρ.complexL S s ≠ 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Shares
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Labels for finite reads

A label comprises the original label `base` and shares summing to its
signal. `ι` should be finite and nonempty when specifying a read.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Label with shares of a signal. -/
@[ext]
structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base

namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}

instance instFinite [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => ite_eq_right h), ite_eq_left rfl]

instance instNonempty [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty

end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace View

/-- Extended view including copies of the additive shares. The sites
used are the origin and those in the list. -/
def read [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : View Plane (Shares ι x) :=
  V.comap Shares.base ⊔
    (copy 0 Shares.part ⊔
      join fun i => copies (s i) fun z => z.part i)

section
variable [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)

@[simp]
lemma rel_read (t : Plane) (a b : Shares ι x) :
    (V.read x s).rel t a b ↔ V.rel t a.base b.base ∧
      (t = 0 → a.part = b.part) ∧ ∀ i, t ∈ s i → a.part i = b.part i :=
  Iff.rfl

end

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Bridge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From sector operations to Bose pressure comparisons

We give some variants of the sector kernel lemma used to prove the Bose laws.
For coefficient calculations it helps to work over the pricing field after
sending each signal to a series.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/-! ## Coefficient formulas -/

/-- Realize a signal as a series at a label. -/
def series (P : Pricing R K) (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map P.map))

section

variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)

/-- Single-copy coefficients for this pricing and weight. -/
def entry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * series P l (T.powers d.2))

/-- The priced graded array. -/
def table : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.entry P w

/-- Degree leg placement. Independent of prices etc. -/
def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView

end

/-! ## Kernel comparisons -/

open Function

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Face
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The face principle on taps

Weight row variables and taps with arbitrary signed numbers.
A series lies above a plane if the row weight at each degree of its
support is at least the given charge. Its face series keeps only
the coefficients exactly at the charge.

We develop just enough elementary face algebra to use the following rule.
If each tap series lies above a plane (charge given by the tap weight),
we can replace it by its face series without increasing pressure, provided
the system weight series has weight zero on its support. See
`Bose.press_face` for a version that also works with a face of
the weight series.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

section Series

variable {B K : Type} [CommSemiring K]

/-- A coefficient and its face value, at given height above the plane. -/
structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0

open MvPowerSeries

/-- All coefficients are at or above a plane, with a specified face series. -/
def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPowerSeries B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (coeff d F) (coeff d G)

end Series

/-! ## Application to Bose systems -/

open Graded

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Defs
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

/-- Add rows `u,v` (indexed by false and true respectively) at pairs
`A,B`, and a tap of `u` at `J`. We'll also multiply the weight by
a pairing phase: see `LocalData.pairedWeight`. -/
def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_SimpleMask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simple masks and coverage

The exchange argument uses simple masks, with each clause a
single affine function. Every PL profile negative at zero can
be **exactly** covered on its positive part by finitely many
simple masks with smaller or equal profiles.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open OAI.NumberTheory.Transcendence.Tensor

/-- A mask with one affine function per clause. -/
structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  head_lt : ∀ y, head.b < (row y).b

attribute [instance] SimpleMask.fintype

namespace SimpleMask

variable (F : SimpleMask)

/-- The actual mask. -/
abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j

abbrev profile := F.mask.profile

/-! ### Exact coverage -/

end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Cover
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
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

/-- Eligibility for the tag pressure inequality. -/
structure Bose.Eligible (T : Bose R L X) (p : ℕ) (z : Signal R L X)
    (F : SimpleMask) (n : ℕ) : Prop where
  read : T.Read z 0
  neg : F.head.b < 0
  small : n ≤ p
  gap : ∃ (l : PL) (δ : ℝ), T.Tag p n z l ∧ 0 < δ ∧ ∀ P, F.profile P + δ ≤ l P

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Sides
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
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

namespace Bose

/-- A simple mask, with arbitrary intercepts. -/
def maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))

/-- Exchange the simple mask. (We must also insert the phase, below.) -/
def phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofModel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Model cost: setup

We work at a fixed pricing and scale throughout the proof of the
mask theorem. The main object studied is the pressure of a linear
model - rows tapped along linear forms. We start with elementary
comparison lemmas.
-/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

/-- Common parameters in the proof of the mask theorem. -/
structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Coordinate linear form. -/
def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1

variable [Fintype Y] [Finite I] [Finite J]

@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]

@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]

variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

namespace Setup

-- Deliberately explicit in r, a and A lest the many models be confused.
def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t

/-- The model cost for a single row with all tapped forms equal
to that row coordinate. -/
def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofRegular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular models and finiteness

A regular model has strictly lower intercept on a tapped form
than on each row it uses, with the exception that we allow equal
pairs (both site and intercept must agree). To bound pressure from
above we can tap the constituent coordinates instead, reducing to
independent scalar models. Those are finite by the increment principle
and finiteness of a single wire.
-/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Comparison of pairs for regularity. -/
def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b

/-- Regular placements respect the dependency of each form
on the row coordinates. -/
def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofExtrusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extrusion

We prove an extrusion formula for regular linear models, directly
for the given price (also in thermal applications). This is
`r:extrusion`, replacing the use of homogeneity with a midpoint
argument. Duplicating a complete family of taps with placements
shifted by a pair with negative intercept, the increase in pressure
is the number of rows times the Bose integral of the associated
hinge.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K Y I : Type} [CommRing R] [Field K]

noncomputable section

/-- A complete tap family includes the coordinate forms at
their row pairs. -/
def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y

/-- Duplicate placements with the second copy translated by `d`. -/
def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofBox
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating extrusion

A list of extrusion shifts produces copies translated by all
subset sums. Their evaluations are bounded above by the sum of
hinges. The greedily optimal subset sum (take precisely the positive
shifts at the given momentum) also lets us switch any one shift in
or out.
-/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- All subset sums. -/
def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l

instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)

lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx

lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _

instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩

/-- Multiple extrusions indexed by subset sums. -/
def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofScalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar formula

For a regular model with one row, tapped only along the
coordinate form itself (always include the distinguished tap
at the row's own placement), cost equals the Bose integral
of the excess of the tap envelope over the row.

We use extrusion and `eq_integral_bose`: the proposed price is
sandwiched by hinge sums because these can be added with known
price using extrusion.
-/

noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

open Filter
open scoped Topology

variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]

/-- Convex profile generated by placements `a`. -/
def env (a : I → Pair) : PL := finSup (fun i => (a i).pl)

/-- A distinguished tap with maximal intercept. All ties must
have identical placement. -/
structure TopTap (a : I → Pair) (c : Pair) : Prop where
  mem : ∃ i, a i = c
  below : ∀ i, Below (a i) c

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Proof
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mask theorem

We complete the proof of `Mask.Law`, using the general tap
upper bound obtained via extrusion.

* For the upper bound, pay for adding side rows using the
  scalar formula; then add the head taps.
* For the lower bound we have to know that the independent
  dummy system costs at least the dummy integral. We use
  *completion*: one by one, tap each side variable also at
  the head profile. By the tap upper bound this costs at most
  the increase in dummy integral. At full completion we are
  back in the case of independently tapped rows, where the
  scalar formula applies again.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose

namespace BoseInsertion.Setup

variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (S : Setup R K) (M : Mask)

/-! ### Side costs -/

def side (p : Plane) : ℝ :=
  ∑ y, (M.sideProfile y p - M.row y p)

def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2

/-! ### Mask upper bound -/

/-! ### One-coordinate completion -/

section Complete

variable (y : M.Y)

/-- Add copies of the head facets to the side clause `y`. -/
abbrev complete : Mask :=
  { M with
    J x := M.J x ⊕ { _i : M.I // x = y }
    finiteJ _ := inferInstance
    side x := Sum.elim (M.side x) (fun j => M.head j)
    side_lt x := Sum.rec (M.side_lt x) (fun j => M.head_lt j x) }

/-- Profile at which we can already read the variable `y` before completing it,
in the dummy system. -/
def reach : PL := M.sideProfile y ⊔ (complete M y).profile

end Complete

/-! ### Mask lower bound -/

/-- Mask tap coefficients on the side variables. -/
def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)

end BoseInsertion.Setup

open BoseInsertion

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_ArtinHasse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin–Hasse integrality

We prove the integrality using the Dwork criterion rather than the Euler product.
-/

noncomputable section
open PowerSeries

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The Dwork criterion -/

/-! ## Functional equation of the Artin–Hasse exponential -/

variable {K : Type*} [Field K]

variable (K) in
open scoped Classical in
/-- Logarithm of the Artin–Hasse exponential. -/
@[expose] def logSeries (q : ℕ) : PowerSeries K :=
  mk fun n => if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0

variable [CharZero K]

variable (K) in
/-- Artin–Hasse exponential. -/
@[expose] def series (q : ℕ) : PowerSeries K :=
  subst (logSeries K q) (exp K)

/-! ## Integrality -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of tag certificates

Lowering, functoriality, linear operations.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}

/-- Decrease tag. -/
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Rescale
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

namespace BoseWeight

/-- Action of rescaling row variables. -/
@[expose]
def rescale (c : X → R) : BoseWeight R L X →+* BoseWeight R L X :=
  RingHom.pi fun l => (MvPowerSeries.rescale c).comp (Pi.evalRingHom _ l)

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support representations

Every nonnegative positively homogeneous PL function is
* the support of a cell, if convex (`PL.Cvx`, i.e., represented as a finite
  maximum of affine functions);
* in general, a finite minimum of supports;
* convertible into a support by adding a support (DC).

The DC correction can be taken in common for a finite family.
This is the step needed for common Minkowski addition in the finite-read costs proof.
-/

section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}

/-- Nonnegative homogeneous convex PL functions are supports of cells. -/
lemma Cvx.exists_cell (hf : f.Cvx) (hh : f.Homog) (hn : 0 ≤ f) :
    ∃ K : Cell, K.support = f := by
  obtain ⟨s, hs, eq⟩ := hf.exists_lin hh
  refine ⟨Cell.hull s, PL.ext fun P => eq_of_forall_ge_iff fun r => ?_⟩
  rw [Cell.support_hull_le]
  have h : f P ≤ r ↔ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
    rw [eq, sup'_apply, Finset.sup'_le_iff]
    simp
  rw [← h]
  exact ⟨And.right, fun h => ⟨(hn P).trans h, h⟩⟩

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Lattice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cell intersections via infimal convolution

The intersection of two cells is again a cell.
Its support is obtained by infimal convolution: the minimum of the sum
of supports on all pairs of momenta summing to the given one.

We derive polyhedrality directly from the PL results on convolution,
thus avoiding the need for a separate polytope duality theory.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable (K L : Cell)

lemma finiteConv_support : K.support.FiniteConv L.support :=
  PL.finiteConv_of_nonneg K.support_nonneg L.support_nonneg

lemma intersection :
    ∃ M : Cell, (M : Set Plane) = (K : Set Plane) ∩ L ∧
      M.support = K.support.conv L.support := by
  have h := K.finiteConv_support L
  have cv := K.cvx_support.conv L.cvx_support h
  have hg := K.homog_support.conv L.homog_support h
  have hn := PL.conv_nonneg K.support_nonneg L.support_nonneg
  obtain ⟨M, hM⟩ := cv.exists_cell hg hn
  refine ⟨M, Set.ext fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩, hM⟩
  · refine K.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add P 0
  · refine L.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add 0 P
  · rintro ⟨hxK, hxL⟩
    refine M.mem_iff.mpr fun P => ?_
    rw [hM]
    obtain ⟨Q, R, rfl, hQR⟩ := h.attain P
    rw [hQR, inner_add_right]
    exact add_le_add (K.inner_le_support hxK _) (L.inner_le_support hxL _)

instance instLattice : Lattice Cell where
  inf K L := {
    carrier := (K : Set Plane) ∩ L
    zero_mem' := ⟨K.zero_mem, L.zero_mem⟩
    fg' := by
      obtain ⟨M, h, _⟩ := K.intersection L
      rw [← h]
      exact M.fg
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h g _ hx := ⟨h hx, g hx⟩

@[simp] lemma coe_inf : ((K ⊓ L : Cell) : Set Plane) = (K : Set Plane) ∩ L := rfl

@[simp] lemma mem_inf {x : Plane} : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-- Profile for a finite read: nonnegative, positively homogeneous, piecewise linear. -/
structure Profile extends PL where
  homog : toPL.Homog
  nonneg : 0 ≤ toPL

namespace Profile

lemma toPL_injective : Function.Injective toPL := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance instFunLikePlaneReal : FunLike Profile Plane ℝ where
  coe f := f.toPL
  coe_injective := DFunLike.coe_injective.comp toPL_injective

variable (f g : Profile) (p : Plane)

@[ext]
lemma ext {f g : Profile} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h

@[simp] lemma toPL_apply : f.toPL p = f p := rfl
lemma apply_nonneg : 0 ≤ f p := f.nonneg p

instance instZero : Zero Profile where
  zero := ⟨0, PL.homog_zero, le_rfl⟩

@[simp] lemma toPL_zero : (0 : Profile).toPL = 0 := rfl
@[simp] lemma zero_apply : (0 : Profile) p = 0 := rfl

instance instMax : Max Profile where
  max f g := ⟨f.toPL ⊔ g.toPL, f.homog.sup g.homog, le_sup_of_le_left f.nonneg⟩

instance instMin : Min Profile where
  min f g := ⟨f.toPL ⊓ g.toPL, f.homog.inf g.homog, le_inf f.nonneg g.nonneg⟩

instance instLE : LE Profile := ⟨fun f g => ∀ p, f p ≤ g p⟩
instance instLT : LT Profile := ⟨fun f g => f.toPL < g.toPL⟩

instance instDistribLattice : DistribLattice Profile :=
  Function.Injective.distribLattice toPL toPL_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma zero_le : 0 ≤ f := f.nonneg

instance instOrderBot : OrderBot Profile where
  bot := 0
  bot_le := zero_le

@[simp] lemma bot_eq_zero : (⊥ : Profile) = 0 := rfl
@[simp] lemma toPL_sup : (f ⊔ g).toPL = f.toPL ⊔ g.toPL := rfl
@[simp] lemma toPL_inf : (f ⊓ g).toPL = f.toPL ⊓ g.toPL := rfl
@[simp] lemma sup_apply : (f ⊔ g) p = max (f p) (g p) := rfl
@[simp] lemma inf_apply : (f ⊓ g) p = min (f p) (g p) := rfl

@[simp]
lemma finset_inf'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Profile) (p : Plane) :
    (s.inf' hs F) p = s.inf' hs (fun i => F i p) :=
  map_finset_inf' (⟨fun f => f p, fun _ _ => rfl⟩ : InfHom Profile ℝ) hs F

instance instAdd : Add Profile where
  add f g := ⟨f.toPL + g.toPL, f.homog.add g.homog, fun p =>
    add_nonneg (f.apply_nonneg p) (g.apply_nonneg p)⟩

@[simp] lemma toPL_add : (f + g).toPL = f.toPL + g.toPL := rfl
@[simp] lemma add_apply : (f + g) p = f p + g p := rfl

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

/-- Profile of copies held on a cell. -/
def profile (K : Cell) : Profile :=
  ⟨K.support, K.homog_support, K.support_nonneg⟩

variable (K L : Cell)

@[simp] lemma profile_toPL : K.profile.toPL = K.support := rfl

@[simp] lemma profile_zero : profile 0 = 0 :=
  Profile.toPL_injective support_zero

@[simp] lemma profile_add : (K + L).profile = K.profile + L.profile :=
  Profile.toPL_injective (support_add ..)

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Birth errors

We formalize t:birth for use in constructing the clock and pulse.
Contexts with all-classical legs, a finite nonempty label set, and
a full label at the center are packaged as `State`s.

When we extend a context by a fresh-label gadget with small birth error,
we want old comparison arguments to still work after paying this error.
In particular an old read whose price was almost full (saturated)
should still be expensive. This requires the birth-error estimate
to hold *also in the presence of the read*.

Accordingly we define birth error in a way that composes and can be
applied even in the presence of other legs. Extending states along
a morphism with birth error ε means paying, in every pushout, a fixed
nominal price plus an amount in [0, ε]. The pushout notion here is
very concrete: all compatible pairs of labels, inheriting both sets of
legs.

`Can S ε P` describes what we can build on top of state `S` by
a sequence of births with total error at most ε. It is like a
specification in a program logic. For example to split an integer signal
`x`, we may aim for

    Can S ε fun T f y => y + (...) = x ∘ f ∧ ...

asking that, in the end, we get a signal `y` with a certain property
in our final state. Intermediate specifications compose by
`Can.bind`, since they are guaranteed in every later extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

/-- A centered label tensor, as a finite nonempty label space with a
`View`. We always read prices and preservation after centering. -/
structure State where
  /-- Labels. -/
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  /-- View (to be centered). -/
  view : View Plane E

attribute [instance] State.finite State.nonempty

/-- Centered view: the leg(s) at the origin include the full label. -/
noncomputable abbrev State.center (S : State) := S.view.center

/-- An extension of states: pulls back constants of the local classical
indices to constants of the new local classical indices. -/
structure Hom (S T : State) where
  /-- Projection of labels. -/
  proj : T.E → S.E
  /-- Old local information is available. -/
  map : S.center.comap proj ≤ T.center

variable {S T U V : State}

instance instCoeFunHomForallE : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩

/-- Identity map. -/
def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩

/-- Composition of extensions, in diagram order. -/
def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩

/-- Free amalgamation/pushout. Requiring the pointwise description
avoids going through categorical universal properties.

```
    S --f--> T
    |        |
    g        h
    ↓        ↓
    U --i--> V
```
-/
structure Square (f : Hom S T) (g : Hom S U) (h : Hom T V) (i : Hom U V) : Prop where
  /-- The projections commute. -/
  comm (x : V.E) : f (h x) = g (i x)
  /-- All compatible pairs occur. -/
  pair (x : T.E) (y : U.E) (hxy : f x = g y) : ∃ z : V.E, h z = x ∧ i z = y
  /-- No extra information is available in `V`. -/
  rel {s : Plane} {x y : V.E} :
    T.center.rel s (h x) (h y) → U.center.rel s (i x) (i y) → V.center.rel s x y

/-- Nominal price increment `b`, with birth error at most `ε`:
the bounds on the price increment hold also after any other extension.
For the square in the order above the increment is `price V - price U`. -/
def Nominal (f : Hom S T) (b ε : ℝ) : Prop :=
  ∀ ⦃U V : State⦄ ⦃g : Hom S U⦄ ⦃h : Hom T V⦄ ⦃i : Hom U V⦄, Square f g h i →
    ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)

/-- Extension with birth error at most `ε`. We also require surjectivity,
so that the relevant amalgamations exist (nonempty label sets). -/
structure Born (f : Hom S T) (ε : ℝ) : Prop where
  /-- The projection is surjective. -/
  surj : Function.Surjective f
  /-- There is a nominal price increment. -/
  nominal : ∃ b : ℝ, Nominal f b ε

/-- `Can S ε P`: we can extend, paying birth error at most ε, to get
a signal with property `P` forever (property can use the data of `S`
pulled back to the later world). -/
def Can (S : State) (ε : ℝ) {A : Type} (P : (T : State) → Hom S T → (T.E → A) → Prop) :
    Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → A,
    ∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl

@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl

theorem Hom.rel (f : Hom S T) {s x y} (h : T.center.rel s x y) :
    S.center.rel s (f x) (f y) := f.map h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Ops
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh labels and extra legs

Constructors and comparison lemmas for birth errors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}

/-! ### Extra legs -/

/-- Add any new legs to a state. -/
def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)

/-- Extending by those legs. -/
def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩

/-- Adding further legs before and after an extension. -/
def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩

/-! ### Fresh labels -/

variable {X : Type} [Finite X] [Nonempty X]

/-- Extend by new labels in `X`, with additional legs using both the
old and new labels. -/
def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)

/-- Inclusion into this extension. -/
def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Read
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preservation of read costs

The birth-error condition applies also in the context of a finite read.
Indeed the space of labels with additive shares of an old signal in a
new state is a pullback (all consistent pairs). Thus reading forms
a square.

Subtracting estimates on price increments, we see the read cost
changes at most by the birth error.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]

/-- State after reading `x`. -/
noncomputable def State.read (S : State) (x : S.E → G) (s : ι → Finset Plane) : State :=
  .mk (Shares ι x) (S.view.read x s)

variable (x : S.E → G) (s : ι → Finset Plane)

/-- Extending by a read. -/
noncomputable def readHom : Hom S (S.read x s) :=
  ⟨Shares.base, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Shares.base (h.2 he)⟩⟩

/-- Comparison of the read states. -/
noncomputable def Hom.read (f : Hom S T) : Hom (S.read x s) (T.read (x ∘ f) s) :=
  let g (a : Shares ι (x ∘ f)) : Shares ι x := ⟨f a.base, a.part, a.sum_part⟩
  ⟨g, fun _ _ _ h => ⟨⟨(f.rel ((readHom _ s).rel h)).1, h.1.2⟩,
    fun he => congrArg g (h.2 he)⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_Increment
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Intersecting submodularity of diagonal prices

The proof of Lemma `lem:submod` in the manuscript uses two integer weight
specializations to obtain a one-site inequality. We verify the weights on
their specified supports and the telescoping argument for finite sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

/-- The one-site inequality (equation `eq:width-increment`). -/
def DiminishingIncrements : Prop :=
  ∀ ⦃I A : Finset α⦄ ⦃z : α⦄, I.Nonempty → I ⊆ A → z ∉ A →
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I

/-- The price inequality for finite sets with nonempty intersection. -/
def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B

end Increments

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_PlacementConvexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_PatchPrice
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of placed prices when all the endpoints belong to a patch. -/
def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- All rescaled finite prices at the same point have the specified limits. -/
def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_EuclideanPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_WidthPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_LocalPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_MinkowskiSupport
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_TriangleDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

/-- The one-variable profile used to recover the even moments of a hemisphere restriction. -/
noncomputable def gaussianAbsProfile (a : ℝ) : ℝ :=
  ∫ x, |x + a| ∂gaussianReal 0 1

open scoped RealInnerProductSpace

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Soup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

end Multiset
end
end
end


