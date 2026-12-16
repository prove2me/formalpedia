-- Prove2me | Definitions.hex_5a.hex_23.Def_OAIQ846ER001
-- name    : OAIQ846ER001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:25:57.225202+00:00
-- url     : https://prove2.me/theorems/5a23cc6a-b449-54d3-819c-b6b10bddd84e
-- title:
--   Definitions bundle OAIQ846ER001 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2235 declarations of OpenAI's Lean: 1523 definitions, 78 inductive types or structures, 22 instances, 611 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_0`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_23`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_25`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_26`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_28`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_32`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_49`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_52`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_59`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_7`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_83`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_87`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2517_1_96`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_0`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_130`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_31`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_35`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_37`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_38`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_39`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_45`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_64`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_71`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_77`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_80`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_81`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_83`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_88`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec24571_2671_1_9`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_173`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_24`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_41`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_42`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_43`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_44`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_45`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_5155_1_46` and 1561 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Low_Dilation`, `ExtendedRiemannHypothesis_Activation_Transfer_Profile`, `ExtendedRiemannHypothesis_Activation_Transfer_Ulim`, `ExtendedRiemannHypothesis_Angular_Defs`, `ExtendedRiemannHypothesis_Angular_Radial`, `ExtendedRiemannHypothesis_Clock_Geometry_Frame`, `ExtendedRiemannHypothesis_Clock_Geometry_Grid`, `ExtendedRiemannHypothesis_Clock_Geometry_Motion`, `ExtendedRiemannHypothesis_Clock_Geometry_Rigid`, `ExtendedRiemannHypothesis_Clock_Geometry_RigidBase`, `ExtendedRiemannHypothesis_Clock_Integer_Estimates`, `ExtendedRiemannHypothesis_Clock_Integer_Run`, `ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`, `ExtendedRiemannHypothesis_Clock_Window_Definitions`, `ExtendedRiemannHypothesis_Clock_Window_Slope`, `ExtendedRiemannHypothesis_DedekindZeta`, `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_LFunction_EulerFactors`, `ExtendedRiemannHypothesis_LFunction_Galois`, `ExtendedRiemannHypothesis_Marginal_Kernel`, `ExtendedRiemannHypothesis_Marginal_WittInterpolation`, `ExtendedRiemannHypothesis_Marginal_WittPacking`, `ExtendedRiemannHypothesis_Pressure_Bose_Slices`, `ExtendedRiemannHypothesis_Pressure_Exchange_Sides`, `ExtendedRiemannHypothesis_Pressure_Split`, `ExtendedRiemannHypothesis_Pressure_Tag_Data`, `ExtendedRiemannHypothesis_Pressure_Tag_Integral`, `ExtendedRiemannHypothesis_Pressure_Tag_Paired`, `ExtendedRiemannHypothesis_Pressure_Tag_Valuation`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Direct`, `ExtendedRiemannHypothesis_Price_Envelope_Extract`, `ExtendedRiemannHypothesis_Price_Envelope_Hull`, `ExtendedRiemannHypothesis_Price_Envelope_Relay`, `ExtendedRiemannHypothesis_Price_Height_Amp`, `ExtendedRiemannHypothesis_Price_Height_Arithmetic`, `ExtendedRiemannHypothesis_Price_Joint_Coupling`, `ExtendedRiemannHypothesis_Price_Joint_Cut`, `ExtendedRiemannHypothesis_Price_Joint_Exterior`, `ExtendedRiemannHypothesis_Price_Limit`, `ExtendedRiemannHypothesis_Price_Movement`, `ExtendedRiemannHypothesis_Primes_BandOps`, `ExtendedRiemannHypothesis_Primes_ChebotarevProof`, `ExtendedRiemannHypothesis_Primes_Digit_Coord`, `ExtendedRiemannHypothesis_Primes_Dirichlet`, `ExtendedRiemannHypothesis_Primes_Gaussian_Bounds`, `ExtendedRiemannHypothesis_Primes_Gaussian_Contour`, `ExtendedRiemannHypothesis_Primes_Gaussian_Kernel`, `ExtendedRiemannHypothesis_Primes_Gaussian_Mellin`, `ExtendedRiemannHypothesis_Primes_Gaussian_Spec`, `ExtendedRiemannHypothesis_Primes_Round_Mesh`, `ExtendedRiemannHypothesis_Primes_Round_Numerics`, `ExtendedRiemannHypothesis_Primes_Round_Sampling`, `ExtendedRiemannHypothesis_Primes_Select_Dominance`, `ExtendedRiemannHypothesis_Primes_Select_Proof`, `ExtendedRiemannHypothesis_Rational`, `ExtendedRiemannHypothesis_Rectangle`, `ExtendedRiemannHypothesis_Reflection_Fan_Basic`, `ExtendedRiemannHypothesis_Reflection_Mirror_Spec`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistControlled`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistForm`, `ExtendedRiemannHypothesis_Reflection_Mirror_TwistTag`, `ExtendedRiemannHypothesis_Resonance_Circuit`, `ExtendedRiemannHypothesis_Resonance_Construct_Pulse`, `ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry`, `ExtendedRiemannHypothesis_Resonance_Geometry_Bins`, `ExtendedRiemannHypothesis_Resonance_Geometry_Defs`, `ExtendedRiemannHypothesis_Resonance_Geometry_Fraction`, `ExtendedRiemannHypothesis_Resonance_Geometry_Mirror`, `ExtendedRiemannHypothesis_Resonance_Geometry_Support`, `ExtendedRiemannHypothesis_Resonance_Geometry_Wall`, `ExtendedRiemannHypothesis_Resonance_Integration_Foundation`, `ExtendedRiemannHypothesis_Resonance_Params`, `ExtendedRiemannHypothesis_Resonance_Propagate_Band`, `ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`, `ExtendedRiemannHypothesis_Resonance_Propagate_Potential`, `ExtendedRiemannHypothesis_Resonance_Secant_Budget`, `ExtendedRiemannHypothesis_Resonance_Seed_Bank`, `ExtendedRiemannHypothesis_Resonance_Sig`, `ExtendedRiemannHypothesis_Resonance_Tangent_Defs`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_Resonance_Tangent_Multiply`, `ExtendedRiemannHypothesis_Resonance_Tangent_Psi`, `ExtendedRiemannHypothesis_Resonance_Tangent_Zones`, `ExtendedRiemannHypothesis_SeriesBlocks`, `ExtendedRiemannHypothesis_TensorRate_Basic`, `ExtendedRiemannHypothesis_TensorRate_Blocks`, `ExtendedRiemannHypothesis_TensorRate_Copy_Mask`, `ExtendedRiemannHypothesis_TensorRate_Crossing`, `ExtendedRiemannHypothesis_TensorRate_FullWidth`, `ExtendedRiemannHypothesis_TensorRate_LogApprox`, `ExtendedRiemannHypothesis_TensorRate_MeanWidth`, `ExtendedRiemannHypothesis_TensorRate_Placement`, `ExtendedRiemannHypothesis_TensorRate_Powers`, `ExtendedRiemannHypothesis_TensorRate_PriceImage`, `ExtendedRiemannHypothesis_TensorRate_Semiring`, `ExtendedRiemannHypothesis_TensorRate_Width`, `ExtendedRiemannHypothesis_TensorRate_Wiring`, `ExtendedRiemannHypothesis_Zeta_PrincipalDefs`, `ExtendedRiemannHypothesis_Zeta_Symmetry`, `Transcendence_Arith_Adele_Ideal`, `Transcendence_Arith_Adele_Ray`, `Transcendence_Arith_Adelic_Defs`, `Transcendence_Arith_Artin_AnalyticDedekind`, `Transcendence_Arith_Artin_BrauerGlue`, `Transcendence_Arith_Artin_BrauerSylow`, `Transcendence_Arith_Artin_Coind`, `Transcendence_Arith_Artin_CoindCharacter`, `Transcendence_Arith_Artin_EulerPolynomial`, `Transcendence_Arith_Artin_Pairing`, `Transcendence_Arith_CFT_Existence`, `Transcendence_Arith_CFT_Kummer`, `Transcendence_Arith_Cyclo_Character`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Geometry_Transfer`, `Transcendence_Arith_Herbrand`, `Transcendence_Arith_Local_Adic`, `Transcendence_Arith_Local_Basic`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_BaseField`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_RelativeLemmas`, `Transcendence_Arith_Prime_PrimeIdeal`, `Transcendence_Arith_Prime_Tauberian`, `Transcendence_Arith_Relative`, `Transcendence_Arith_RingOfIntegers`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_SUnitDirichlet`, `Transcendence_Arith_Scl_Cuts`, `Transcendence_Arith_Scl_Generate`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Search`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Arith_Thesis_Global`, `Transcendence_Arith_Thesis_Integration`, `Transcendence_Arith_Thesis_Local`, `Transcendence_Arith_Thesis_Positive`, `Transcendence_Arith_Thesis_Psi`, `Transcendence_Arith_Thesis_Unfold`, `Transcendence_MatrixApprox_Defs`, `Transcendence_PadicLogarithms_Log_Basic`, `Transcendence_PadicLogarithms_Log_Def`, `Transcendence_PadicLogarithms_Log_Disc`, `Transcendence_PadicLogarithms_Log_Exp`, `Transcendence_PadicLogarithms_Log_Series`, `Transcendence_PeriodRelations_Frobenius_CharacterSums`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_Schanuel_CAT_Basic`, `Transcendence_Schanuel_CAT_PointedLimit`, `Transcendence_Schanuel_Cube_Displacement`, `Transcendence_Schanuel_Cube_Geodesic`, `Transcendence_Schanuel_Cube_Grid`, `Transcendence_Schanuel_Cube_Scaffold`, `Transcendence_Schanuel_TensorHeight_FiniteGeneration`, `Transcendence_Schanuel_TensorHeight_Local`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Schanuel_TensorPrice_Basic`, `Transcendence_Schanuel_TensorPrice_Duality`, `Transcendence_Schanuel_TensorPrice_Labels`, `Transcendence_Schanuel_TensorPrice_Menu`, `Transcendence_Schanuel_TensorPrice_Square`, `Transcendence_Schanuel_ThermalPrice_CompactSelection`, `Transcendence_Schanuel_ThermalPrice_Defs`, `Transcendence_Schanuel_ThermalPrice_Eigenvector`, `Transcendence_Schanuel_ThermalPrice_Height`, `Transcendence_Schanuel_ThermalPrice_Operator`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_FilterAverage`, `Transcendence_Shared_GaussianAbsolute`, `Transcendence_Shared_GenericPoint`, `Transcendence_Shared_Grid_Mv`, `Transcendence_Shared_Grid_Vandermonde`, `Transcendence_Shared_PowerSpan`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Extraction`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Shared_SpectralBooks_Rigidity`, `Transcendence_Shared_SpectralBooks_Sector`, `Transcendence_Shared_SpectralBooks_Wick`, `Transcendence_Shared_Wave`, `Transcendence_Shared_ZariskiCurve`, `Transcendence_Tensor_Diagonal_BoundCore`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLLogic`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskCable`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_DiskWindow`, `Transcendence_Tensor_Diagonal_GrammarKnit`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_MesoSpec`, `Transcendence_Tensor_Diagonal_PatchLocal`, `Transcendence_Tensor_Diagonal_PhaseABus`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_Scale`, `Transcendence_Tensor_Diagonal_SeparatorSpec`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Diagonal_SoupCalculus`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Symmetric`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Mask`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Price_Width`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Realize`, `Transcendence_Torsion_ZHat`.
--
--   **Imports.** It imports the published bundle `Def_HeckeArtinLFunctions`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER003`, `OAIQ846ER004`, `OAIQ846ER005`, `OAIQ846ER006`, `OAIQ846ER007`, `OAIQ846ER008`, `OAIQ846ER010`, `OAIQ846ER011`, `OAIQ846ER012` and `OAIQ846ER044`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.decimal_q846`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q846` and `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_q846`; the proofs of `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.decimal_q846`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q846` and `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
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
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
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
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout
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

/-! ## Tensor products -/

def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

/-! ## Shared labels -/

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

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

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Dilation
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

namespace Momentum

variable {c : ℝ}

/-- Common closure calculation: a homeomorphism under which a parametrization
is scaled preserves the closure of its range. -/
lemma scale_closure {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y]
    (hc : 0 < c) (f : X → Y) (e : Y ≃ₜ Y) (h : ∀ x, e (f x) = f (c • x)) :
    e ⁻¹' closure (range f) = closure (range f) := by
  have hs : Function.Surjective (fun x : X => c • x) :=
    fun x => ⟨_, smul_inv_smul₀ hc.ne' x⟩
  have hi : e '' closure (range f) = closure (range f) := by
    rw [e.image_closure, ← range_comp,
      show e ∘ f = f ∘ (c • ·) from funext h, hs.range_comp]
  simpa only [hi] using preimage_image_eq (closure (range f)) e.injective

/-- Positive dilation on extended reals. -/
def scaleE (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ _ hc).withTopCongr.withBotCongr

lemma scaleE_coe (hc : 0 < c) (x : ℝ) : scaleE hc x = ↑(c * x) := by rfl

end Momentum

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Profile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Continuous extension of piecewise linear profiles to momentum space
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open Momentum Filter

lemma cont_add (c : ℝ) : Continuous (fun x : EReal => x + c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x,c)) (by simp) (by simp)).tendsto.comp
    (continuousAt_id.prodMk_nhds tendsto_const_nhds)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PL
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Ulim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimits of sets via ultralimits of witnesses
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set

variable {I X : Type} [TopologicalSpace X]

/-- Ultrafilter limit of sets. Equivalently, every neighborhood of `x` meets almost all
of the sets. We formulate it as: given any large set of indices and neighborhood,
some index therein works. -/
def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}

namespace ulim

variable {U : Ultrafilter I} {S : I → Set X} {x : X}

lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)

/-- To reason about a specified point of the limiting set, one may refine the index
so it becomes the limit of a net of witnesses. -/
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩

lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))

lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib

lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'

lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))

end ulim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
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

/-- The distance variable's measure in Λ. -/
@[expose] def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Radial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Λ: ray integrals, tails and shells
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

instance instSigmaFiniteRealRayMeasure : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Simplex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

namespace Table

@[inline] def ok (v : Int) (strict : Bool) : Bool :=
  if strict then v > 0 else v ≥ 0

end Table
end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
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

abbrev lt (a b : ℝ) := a < b
abbrev eq (a b : ℝ) := a = b

end RealTerm
end
end

namespace Pack
open RealTerm

variable {b c : Nat}

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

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

variable {b : Bool} {x y : ℝ}

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
end

theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem one_rule : (0 : ℝ) < 1 := by norm_num

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem pow (x : ℝ) (k n d : Nat) (h : Scale x 1 false n d) :
    Scale (x ^ k) 1 false (n ^ k) (d ^ k) := by
  unfold Scale at *
  rw [h]
  simp [sgn, div_pow]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

end Scale

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

-- Build envelope of outer terms
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
def envelope (x y : ℝ) := max x y

-- Plain comparisons, including negated comparisons (for goals)
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h
theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

theorem zero (d : ℝ) : d * 0 = 0 := mul_zero d
theorem neg (d x y : ℝ) (e : d * x = y) : d * (-x) = -y := by rw [mul_neg, e]

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

/-- Data in a single slot, or the combined data of a tree of slots. -/
structure Event {α : Type u} (l : Filter α) where
  predicate : α → Prop
  proof : l.Eventually predicate

variable {α : Type u} {l : Filter α}

abbrev Event.merge (left right : Event l) : Event l where
  predicate i := left.predicate i ∧ right.predicate i
  proof := left.proof.and right.proof

abbrev Event.empty : Event l where
  predicate _ := True
  proof := Eventually.of_forall (fun _ => True.intro)

/-- This one-field wrapper is the marker in the tactic's local context. -/
structure At (events : Event l) (i : α) : Prop where
  holds : events.predicate i

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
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

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

namespace Frame

variable {p}

@[reducible] noncomputable def ec76579_5155_1_24 :
    Real → Real :=
  @abs Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec76579_5155_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec76579_5155_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec76579_5155_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec76579_5155_1_44 :
    Real → Real :=
  fun (t : Real) ↦ ec76579_5155_1_24 t

@[reducible] noncomputable def ec76579_5155_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec76579_5155_1_46 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec76579_5155_1_68 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec76579_5155_1_121 :
    ENNReal :=
  @OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)

@[reducible] noncomputable def ec76579_5155_1_173 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec76579_5155_1_45 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope fans

The partitions of the momentum plane used in Section "A partition into angular sectors".
They use two linear forms, cutting first on the sign of the first form and then on
the ratio of the second to the first form. There is no requirement that
consecutive cuts be distinct.

The open bins are disjoint. The closed bins cover the plane; each is obtained from
the corresponding open bin by replacing all the strict inequalities with weak
inequalities. In particular an empty open bin between coincident cuts still has
a closed bin.
-/

section
noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Fan
variable {n : ℕ}

/-- Bin indices. -/
inductive Bin (n : ℕ) where
  | back | low | mid (i : Fin n) | high
  deriving DecidableEq, Inhabited

namespace Bin

/-- Rank. `0` is back, `1` is low, `n+2` is high. -/
def rank : Bin n → ℕ
  | back => 0
  | low => 1
  | mid i => i.val + 2
  | high => n + 2

lemma rank_lt (i : Bin n) : i.rank < n + 3 := by
  cases i <;> simp [rank]

lemma rank_injective : Function.Injective (Bin.rank (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [rank] <;> omega

lemma exists_rank (k : ℕ) (hk : k < n + 3) :
    ∃ i : Bin n, i.rank = k := by
  match k with
  | 0 => exact ⟨.back, rfl⟩
  | 1 => exact ⟨.low, rfl⟩
  | k + 2 =>
    by_cases h : k < n
    · exact ⟨.mid ⟨k,h⟩, rfl⟩
    · exact ⟨.high, by rw [rank]; omega⟩

/-- Ordering bins by rank. -/
def equiv : Bin n ≃ Fin (n+3) :=
  Equiv.ofBijective (fun i => ⟨i.rank, i.rank_lt⟩) (by
    constructor
    · intro _ _ e; exact rank_injective (congrArg Fin.val e)
    · rintro ⟨k,hk⟩; obtain ⟨i,rfl⟩ := exists_rank k hk; exact ⟨i,rfl⟩)

instance instFintype : Fintype (Bin n) := Fintype.ofEquiv _ equiv.symm

@[simp]
theorem card : Fintype.card (Bin n) = n+3 := by
  rw [Fintype.card_congr equiv, Fintype.card_fin]

end Bin

end Fan
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

@[reducible] noncomputable def ec20330_2932_1_21 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec20330_2932_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec20330_2932_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec20330_2932_1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec20330_2932_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec20330_2932_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec20330_2932_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec20330_2932_1_72 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec20330_2932_1_109 :
    Real :=
  ec20330_2932_1_21 ec20330_2932_1_36

@[reducible] noncomputable def ec20330_2932_1_112 :
    Real :=
  ec20330_2932_1_21 ec20330_2932_1_58

@[reducible] noncomputable def ec20330_2932_1_245 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec20330_2932_1_246 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec20330_2932_1_329 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec20330_2932_1_47 (@Nat.instNeZeroSucc ec20330_2932_1_62)))

@[reducible] noncomputable def ec20330_3365_1_2 :
    [self : OfNat Real (nat_lit 1)] → Real :=
  @OfNat.ofNat Real (nat_lit 1)

@[reducible] noncomputable def ec20330_3365_1_3 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec20330_3365_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec20330_3365_1_12 :
    [self : HDiv Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv Real Real Real

@[reducible] noncomputable def ec20330_3365_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec20330_3365_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec20330_3365_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec20330_3365_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec20330_3365_1_45 :
    Real :=
  @ec20330_3365_1_2 (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec20330_3365_1_53 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec20330_3365_1_59 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec20330_3365_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec20330_3365_1_64 :
    Real :=
  ec20330_3365_1_5 ec20330_3365_1_22

@[reducible] noncomputable def ec20330_3365_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec20330_3365_1_68 :
    Real :=
  ec20330_3365_1_5 ec20330_3365_1_26

@[reducible] noncomputable def ec20330_3365_1_79 :
    Real → Real → Real :=
  @ec20330_3365_1_12 (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec20330_3365_1_92 :
    Real :=
  ec20330_3365_1_3 ec20330_3365_1_63

@[reducible] noncomputable def ec20330_3365_1_94 :
    Real :=
  @ec20330_3365_1_2 (@One.toOfNat1 Real (@AddMonoidWithOne.toOne Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real Real.instRing))))

@[reducible] noncomputable def ec20330_3365_1_95 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec20330_3365_1_96 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec20330_3365_1_99 :
    Real → Real :=
  ec20330_3365_1_53 ec20330_3365_1_45

@[reducible] noncomputable def ec20330_3365_1_104 :
    Real → Real :=
  ec20330_3365_1_79 ec20330_3365_1_45

@[reducible] noncomputable def ec20330_3365_1_113 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec20330_3365_1_29)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

namespace Frame

@[reducible] noncomputable def ec24571_2517_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec24571_2517_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec24571_2517_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec24571_2517_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec24571_2517_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec24571_2517_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec24571_2517_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec24571_2517_1_49 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec24571_2517_1_52 :
    Real :=
  ec24571_2517_1_7 ec24571_2517_1_25

@[reducible] noncomputable def ec24571_2517_1_59 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec24571_2517_1_83 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec24571_2517_1_87 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec24571_2517_1_96 :
    Real :=
  ec24571_2517_1_0 ec24571_2517_1_83

@[reducible] noncomputable def ec24571_2671_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec24571_2671_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec24571_2671_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec24571_2671_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec24571_2671_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec24571_2671_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec24571_2671_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec24571_2671_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec24571_2671_1_64 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec24571_2671_1_71 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec24571_2671_1_77 :
    Real :=
  ec24571_2671_1_9 ec24571_2671_1_39

@[reducible] noncomputable def ec24571_2671_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec24571_2671_1_81 :
    Real :=
  ec24571_2671_1_9 ec24571_2671_1_31

@[reducible] noncomputable def ec24571_2671_1_83 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec24571_2671_1_88 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec24571_2671_1_107 :
    Real :=
  ec24571_2671_1_0 ec24571_2671_1_80

@[reducible] noncomputable def ec24571_2671_1_114 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec24571_2671_1_130 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_RigidBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Rigid approximation of linear observations

Consider the extended-real compactification of a finite-dimensional real vector space
obtained by observing some family of linear coordinates. Every point has a **rigid**
approximating net: each coordinate *finite* at the point can be imposed exactly. Indeed
the projection onto the finite-valued coordinates of a given point takes values in a
finite-dimensional space, so we can correct an approximating net into such a net via
a continuous linear section.

This will allow direct transfer of polyhedral predicates (including rules on sums of
momenta) from finite to compactified momentum space.
-/

section

open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox

/-- Extended reals approaching `t`; exactly equal to `t` if finite. -/
noncomputable def atValue (t : EReal) : Filter EReal :=
  𝓝 t ⊓ principal {u | t ≠ ⊥ → t ≠ ⊤ → u = t}

theorem atValue_le (t : EReal) : atValue t ≤ 𝓝 t :=
  inf_le_left

theorem eventually_eq (x : ℝ) : ∀ᶠ u in atValue x, u = ↑x := by
  have h : ∀ᶠ u in atValue x, (x : EReal) ≠ ⊥ → (x : EReal) ≠ ⊤ → u = ↑x :=
    (inf_le_right : atValue x ≤ _)
      (mem_principal_self _)
  exact h.mono fun _ hu ↦ hu (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Both comparisons against an ordinary real eventually agree with the limit ones. -/
theorem eventually_cmp (t : EReal) (x : ℝ) :
    ∀ᶠ u in atValue t, (u ≤ ↑x ↔ t ≤ ↑x) ∧ (↑x ≤ u ↔ ↑x ≤ t) := by
  rcases lt_trichotomy t (x : EReal) with h|h|h
  · have h' : ∀ᶠ u in atValue t, u < ↑x :=
      atValue_le t (gt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_true hu.le h.le, iff_of_false hu.not_ge h.not_ge⟩
  · subst t
    exact (eventually_eq x).mono fun _ hu ↦ by subst_vars; exact ⟨.rfl, .rfl⟩
  · have h' : ∀ᶠ u in atValue t, ↑x < u :=
      atValue_le t (lt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_false hu.not_ge h.not_ge, iff_of_true hu.le h.le⟩

variable {E I α : Type*}

/-- Rigid approximation to a tuple `t` of extended-real values of observations. -/
noncomputable def approx (obs : I → E → EReal) (t : I → EReal) : Filter E :=
  ⨅ i, comap (obs i) (atValue (t i))

theorem tendsto_approx {f : α → E} {l : Filter α}
    {obs : I → E → EReal} {t : I → EReal} :
    Tendsto f l (approx obs t) ↔ ∀ i, Tendsto (fun x ↦ obs i (f x)) l (atValue (t i)) := by
  simp only [approx, tendsto_iInf, tendsto_comap_iff]
  rfl

theorem tendsto_obs (obs : I → E → EReal) (t : I → EReal) (i : I) :
    Tendsto (obs i) (approx obs t) (atValue (t i)) :=
  tendsto_approx.mp tendsto_id i

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Rigid approximation is possible as soon as topological approximation is. -/
theorem approx_neBot (obs : I → E →ₗ[ℝ] ℝ) {x : α → E} {l : Filter α} [l.NeBot]
    {t : I → EReal} (h : ∀ i, Tendsto (fun j ↦ ↑(obs i (x j))) l (𝓝 (t i))) :
    (approx (fun i x ↦ ↑(obs i x)) t).NeBot := by
  -- Project onto those coordinates finite at t.
  let F := {i // t i ≠ ⊥ ∧ t i ≠ ⊤}
  let y : F → ℝ := fun i ↦ (t i.val).toReal
  have hy (i) : (↑(y i) : EReal) = t i.val := EReal.coe_toReal i.property.2 i.property.1
  let p : E →ₗ[ℝ] F → ℝ := LinearMap.pi fun i ↦ obs i.val
  have hp : Tendsto (fun j ↦ p (x j)) l (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i ↦ EReal.tendsto_coe.mp ?_
    rw [hy]
    exact h i.val
  let z : p.range :=
    ⟨y, p.range.closed_of_finiteDimensional.mem_of_tendsto hp
        (.of_forall fun j ↦ ⟨x j, rfl⟩)⟩
  let δ (j : α) := z - p.rangeRestrict (x j)
  have hδ : Tendsto δ l (𝓝 0) := by
    have hp' : Tendsto (fun j ↦ p.rangeRestrict (x j)) l (𝓝 z) :=
      tendsto_subtype_rng.mpr hp
    simpa only [sub_self] using (tendsto_const_nhds (x := z)).sub hp'
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  -- Correct the approximating net using the linear section.
  refine Tendsto.neBot (f := fun j ↦ x j + s (δ j)) (x := l)
    (tendsto_approx.mpr fun i ↦ tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (.of_forall ?_)⟩)
  · have hc : Tendsto (fun j ↦ (obs i (s (δ j)) : EReal)) l (𝓝 (0 : ℝ)) := by
      apply EReal.tendsto_coe.mpr
      simpa only [map_zero, Function.comp_def, LinearMap.comp_apply] using
        (((obs i).comp s).continuous_of_finiteDimensional.tendsto 0).comp hδ
    have hc' : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (t i, (0 : ℝ)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    simpa only [Function.comp_def, map_add, EReal.coe_add, EReal.coe_zero, add_zero] using
      hc'.tendsto.comp ((h i).prodMk_nhds hc)
  · intro j hb ht
    have he : p.rangeRestrict (s (δ j)) = δ j :=
      LinearMap.ext_iff.mp hs (δ j)
    have he' : p.rangeRestrict (x j + s (δ j)) = z := by
      rw [map_add, he]
      exact add_sub_cancel _ _
    let k : F := ⟨i, hb, ht⟩
    change ((p.rangeRestrict (x j + s (δ j))).val k : EReal) = t i
    rw [he']
    exact hy k

end OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Rigid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

noncomputable section

open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

theorem exists_tendsto_range {α X : Type*} [TopologicalSpace X] {f : α → X} {x : X}
    (h : x ∈ closure (Set.range f)) : ∃ l, l.NeBot ∧ Tendsto f l (𝓝 x) := by
  refine ⟨comap f (𝓝 x), comap_neBot_iff.mpr fun u hu ↦ ?_, tendsto_comap⟩
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp h u hu
  exact ⟨y, hy⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

@[reducible] noncomputable def ec53995_1246_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_1246_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_1246_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_1246_1_17 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_1246_1_26 :
    Real :=
  ec53995_1246_1_3 ec53995_1246_1_11

@[reducible] noncomputable def ec53995_1334_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_1334_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec53995_1334_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_1334_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_1334_1_21 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_1334_1_31 :
    Real :=
  ec53995_1334_1_4 ec53995_1334_1_13

@[reducible] noncomputable def ec53995_1404_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_1404_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_1404_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec53995_1404_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_1404_1_57 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_1404_1_80 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53995_1404_1_96 :
    Real :=
  ec53995_1404_1_0 ec53995_1404_1_45

@[reducible] noncomputable def ec53995_1404_1_184 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec53995_1404_1_243 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec53995_1717_1_16 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_1717_1_39 :
    Nat → Real :=
  fun (n : Nat) ↦ ec53995_1717_1_16 n

@[reducible] noncomputable def ec53995_1717_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))

@[reducible] noncomputable def ec53995_1717_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_1717_1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec53995_1717_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_1717_1_79 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_1717_1_109 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53995_1717_1_130 :
    Real :=
  ec53995_1717_1_16 ec53995_1717_1_56

@[reducible] noncomputable def ec53995_1717_1_238 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ ec53995_1717_1_109 (ec53995_1717_1_39 n)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

@[reducible] noncomputable def ec53995_4367_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_4367_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec53995_4367_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_4367_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_4367_1_28 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec53995_4367_1_34 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53995_4367_1_36 :
    Real :=
  ec53995_4367_1_5 ec53995_4367_1_13

@[reducible] noncomputable def ec53995_4367_1_38 :
    Real :=
  ec53995_4367_1_5 ec53995_4367_1_14

@[reducible] noncomputable def ec53995_4549_1_23 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_4549_1_76 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec53995_4549_1_89 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_4549_1_96 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec53995_4549_1_98 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec53995_4549_1_104 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec53995_4549_1_107 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))

@[reducible] noncomputable def ec53995_4549_1_108 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_4549_1_110 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec53995_4549_1_113 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec53995_4549_1_115 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec53995_4549_1_146 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_4549_1_165 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec53995_4549_1_178 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53995_4549_1_196 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec53995_4549_1_209 :
    Real → Real → Real :=
  fun (η : Real) ↦ ec53995_4549_1_178 η

@[reducible] noncomputable def ec53995_4549_1_214 :
    Real :=
  ec53995_4549_1_23 ec53995_4549_1_89

@[reducible] noncomputable def ec53995_4549_1_226 :
    Real :=
  ec53995_4549_1_23 ec53995_4549_1_76

@[reducible] noncomputable def ec53995_4549_1_229 :
    Real :=
  ec53995_4549_1_23 ec53995_4549_1_96

@[reducible] noncomputable def ec53995_4549_1_426 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec53995_4549_1_586 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10000) (@instOfNatAtLeastTwo Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))

@[reducible] noncomputable def ec53995_4838_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec53995_4838_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec53995_4838_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec53995_4838_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec53995_4838_1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))

@[reducible] noncomputable def ec53995_4838_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec53995_4838_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec53995_4838_1_73 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec53995_4838_1_93 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec53995_4838_1_96 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec53995_4838_1_118 :
    Real → Real → Real :=
  fun (η : Real) ↦ ec53995_4838_1_93 η

@[reducible] noncomputable def ec53995_4838_1_120 :
    Real :=
  ec53995_4838_1_13 ec53995_4838_1_44

@[reducible] noncomputable def ec53995_4838_1_132 :
    Real :=
  ec53995_4838_1_13 ec53995_4838_1_52

@[reducible] noncomputable def ec53995_4838_1_286 :
    Real → Real :=
  fun (η : Real) ↦ ec53995_4838_1_118 η ec53995_4838_1_73

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running the integral clock circuit

The integral circuit has nondeterministic split gates; a split over the clock's
cells is controlled through the identity it realizes and the holding polytopes
of the pieces. This file records that contract and defines `Run`, a big-step
semantics for matrix expressions `Expr` over a letter alphabet.

Rather than iterating all paths through a long product of matrices, we compute
on **vectors**. The syntax is a formula (tree, not DAG); a vector already
computed can be input to more than one branch of a subsequent subcomputation.
Each occurrence of a letter block in the syntax thus costs just one fresh split,
not one per path.

`Run.map` lets us project a run, e.g. to compare with linear cuts in a tag test
or establish free readability modulo an ideal.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']

/-- A split over cells `C`; all pieces satisfy their respective confinement condition. -/
structure IsSplit (hold : C → R → Prop) (x : R) (xs : C → R) : Prop where
  sum_eq : (∑ c, xs c) = x
  held : ∀ c, hold c (xs c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adelic_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

section
variable (p : Option Nat.Primes)

instance instNontriviallyNormedFieldClosureAt : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance

instance instCharZeroClosureAt : CharZero (closureAt p) := by cases p <;> infer_instance

instance instIsAlgClosedClosureAt : IsAlgClosed (closureAt p) := by cases p <;> infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance instNumberFieldSubtypeMemIntermediateFieldRatField (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance instNonempty : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance instPreorder : Preorder (Stage K) := Preorder.lift field

instance instIsDirectedOrder : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Real

variable {K : Type}
  [Field K]
  [NumberField K]

/-- An exponent for the resulting digit. -/
def D (C : ℕ) : ℕ := 100 * (C + 1)

@[reducible] noncomputable def ec11169_2319_1_35 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec11169_2319_1_37 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec11169_2319_1_63 :
    Nat → Real :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_37 B₀

@[reducible] noncomputable def ec11169_2319_1_67 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_37 C

@[reducible] noncomputable def ec11169_2319_1_85 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec11169_2319_1_87 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec11169_2319_1_35 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec11169_2319_1_35

theorem ec11169_2319_1_90 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec11169_2319_1_35 ec11169_2319_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec11169_2319_1_35

@[reducible] noncomputable def ec11169_2319_1_93 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec11169_2319_1_35

@[reducible] noncomputable def ec11169_2319_1_94 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec11169_2319_1_95 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100000) (instOfNatNat (nat_lit 100000))

@[reducible] noncomputable def ec11169_2319_1_111 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec11169_2319_1_35

@[reducible] noncomputable def ec11169_2319_1_123 :
    Nat → Real :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_63 B₀)

@[reducible] noncomputable def ec11169_2319_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec11169_2319_1_143 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec11169_2319_1_159 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec11169_2319_1_214 :
    Real :=
  ec11169_2319_1_37 ec11169_2319_1_95

@[reducible] noncomputable def ec11169_2319_1_216 :
    Real :=
  ec11169_2319_1_37 ec11169_2319_1_85

@[reducible] noncomputable def ec11169_2319_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_289 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec11169_2319_1_254

@[reducible] noncomputable def ec11169_2319_1_328 :
    Real → Nat :=
  @Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)

@[reducible] noncomputable def ec11169_2319_1_349 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  ec11169_2319_1_93 ec11169_2319_1_111

@[reducible] noncomputable def ec11169_2319_1_355 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec11169_2319_1_214

@[reducible] noncomputable def ec11169_2319_1_389 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_159 (ec11169_2319_1_67 C)

@[reducible] noncomputable def ec11169_2319_1_397 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec11169_2319_1_355

@[reducible] noncomputable def ec11169_2319_1_453 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec11169_2319_1_455 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec11169_2319_1_501 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec11169_2319_1_85

@[reducible] noncomputable def ec11169_2319_1_522 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  ec11169_2319_1_349 ec11169_2319_1_111

@[reducible] noncomputable def ec11169_2319_1_545 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_37 (ec11169_2319_1_501 C)

@[reducible] noncomputable def ec11169_2319_1_553 :
    Nat → Real :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_397 (ec11169_2319_1_123 B₀)

@[reducible] noncomputable def ec11169_2319_1_572 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_545 C)

@[reducible] noncomputable def ec11169_2319_1_591 :
    Real :=
  ec11169_2319_1_289 ec11169_2319_1_355

@[reducible] noncomputable def ec11169_2319_1_646 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_159 (ec11169_2319_1_545 C)

@[reducible] noncomputable def ec11169_2319_1_686 :
    Nat → Real :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_289 (ec11169_2319_1_553 B₀)

@[reducible] noncomputable def ec11169_2319_1_833 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  ec11169_2319_1_93 ec11169_2319_1_522 ec11169_2319_1_522

@[reducible] noncomputable def ec11169_2319_1_1931 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec11169_2319_1_37 m)

@[reducible] noncomputable def ec11169_2319_1_1954 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec11169_2319_1_453 (ec11169_2319_1_1931 m)

@[reducible] noncomputable def ec11169_2319_1_1956 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_453 (ec11169_2319_1_37 m) C

@[reducible] noncomputable def ec11169_2319_1_1962 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_1954 m C

@[reducible] noncomputable def ec11169_2319_1_2001 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_1954 m (ec11169_2319_1_501 C)

@[reducible] noncomputable def ec11169_2319_1_2010 :
    Nat → Nat → Nat :=
  fun (C m : Nat) ↦ ec11169_2319_1_328 (ec11169_2319_1_2001 C m)

@[reducible] noncomputable def ec11169_2319_1_2033 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_37 (ec11169_2319_1_2010 C m)

@[reducible] noncomputable def ec11169_2319_1_2047 :
    Nat → Nat → Nat :=
  fun (C m : Nat) ↦ ec11169_2319_1_455 (ec11169_2319_1_2010 C m) ec11169_2319_1_94

@[reducible] noncomputable def ec11169_2319_1_2053 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ Real.exp (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2072 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ @Max.max Real Real.instMax (ec11169_2319_1_2001 C m) ec11169_2319_1_143

@[reducible] noncomputable def ec11169_2319_1_2075 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_453 (ec11169_2319_1_2033 C m) ec11169_2319_1_94

@[reducible] noncomputable def ec11169_2319_1_2080 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_37 (ec11169_2319_1_2047 C m)

@[reducible] noncomputable def ec11169_2319_1_2085 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ @Inv.inv Real Real.instInv (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2121 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_159 ec11169_2319_1_127 (ec11169_2319_1_2085 C m)

@[reducible] noncomputable def ec11169_2560_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec11169_2560_1_33 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) c

@[reducible] noncomputable def ec11169_2560_1_51 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_15 C

@[reducible] noncomputable def ec11169_2560_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec11169_2560_1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec11169_2560_1_85 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec11169_2560_1_98 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec11169_2560_1_124 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec11169_2560_1_127 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec11169_2560_1_150 :
    Real :=
  ec11169_2560_1_15 ec11169_2560_1_58

@[reducible] noncomputable def ec11169_2560_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_181 :
    Real → Real → Real :=
  fun (c : Real) ↦ ec11169_2560_1_127 c

@[reducible] noncomputable def ec11169_2560_1_193 :
    Real :=
  ec11169_2560_1_15 ec11169_2560_1_85

@[reducible] noncomputable def ec11169_2560_1_282 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_124 (ec11169_2560_1_51 C)

@[reducible] noncomputable def ec11169_2560_1_367 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec11169_2560_1_368 :
    Real → Real :=
  ec11169_2560_1_127 ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_378 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec11169_2560_1_85

@[reducible] noncomputable def ec11169_2560_1_467 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_15 (ec11169_2560_1_378 C)

@[reducible] noncomputable def ec11169_2560_1_509 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec11169_2560_1_85 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec11169_2560_1_518 :
    Real :=
  Real.log ec11169_2560_1_509

@[reducible] noncomputable def ec11169_2560_1_556 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec11169_2560_1_58 (ec11169_2560_1_378 C)

@[reducible] noncomputable def ec11169_2560_1_586 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_15 (ec11169_2560_1_556 C)

@[reducible] noncomputable def ec11169_2560_1_599 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2560_1_586 C)

@[reducible] noncomputable def ec11169_2560_1_607 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_124 ec11169_2560_1_150 (ec11169_2560_1_467 C)

@[reducible] noncomputable def ec11169_2560_1_616 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2560_1_607 C)

@[reducible] noncomputable def ec11169_2560_1_623 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_124 (ec11169_2560_1_586 C)

@[reducible] noncomputable def ec11169_2560_1_639 :
    Real → Nat → Real :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec11169_2560_1_616 C) (ec11169_2560_1_33 c)

@[reducible] noncomputable def ec11169_2560_1_648 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec11169_2560_1_173 (ec11169_2560_1_599 C)

@[reducible] noncomputable def ec11169_2560_1_797 :
    Real → Nat → Real :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec11169_2560_1_648 C) (ec11169_2560_1_639 c C)

@[reducible] noncomputable def ec11169_2560_1_961 :
    Real → Real :=
  fun (i : Real) ↦ ec11169_2560_1_368 (Real.log i)

@[reducible] noncomputable def ec11169_2560_1_965 :
    Real → Nat → Real :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_797 c C

@[reducible] noncomputable def ec11169_2560_1_966 :
    Real → Nat → Real :=
  fun (R : Real) ↦ ec11169_2560_1_367 (Real.log R)

@[reducible] noncomputable def ec11169_2560_1_970 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_966 R C

@[reducible] noncomputable def ec11169_2560_1_973 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_966 R (ec11169_2560_1_556 C)

@[reducible] noncomputable def ec11169_2560_1_975 :
    Real → Real :=
  fun (i : Real) ↦ ec11169_2560_1_367 (ec11169_2560_1_961 i) ec11169_2560_1_82

@[reducible] noncomputable def ec11169_2560_1_983 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_181 c (ec11169_2560_1_970 C R)

@[reducible] noncomputable def ec11169_2560_1_1009 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_127 (ec11169_2560_1_983 c C R) ec11169_2560_1_518

namespace Size

variable {C : ℕ}

section

variable {M : ℝ}

@[reducible] noncomputable def ec11169_3888_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec11169_3888_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 400) (instOfNatNat (nat_lit 400))

@[reducible] noncomputable def ec11169_3888_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec11169_3888_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec11169_3888_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec11169_3888_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec11169_3888_1_38 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec11169_3888_1_41 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec11169_3888_1_46 :
    Real :=
  ec11169_3888_1_0 ec11169_3888_1_18

@[reducible] noncomputable def ec11169_3888_1_48 :
    Real :=
  ec11169_3888_1_0 ec11169_3888_1_17

@[reducible] noncomputable def ec11169_3888_1_70 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec11169_3888_1_71 :
    Nat → Nat :=
  ec11169_3888_1_41 ec11169_3888_1_18

@[reducible] noncomputable def ec11169_3888_1_72 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec11169_3888_1_87 :
    Real → Real :=
  ec11169_3888_1_38 ec11169_3888_1_46

@[reducible] noncomputable def ec11169_4270_1_11 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec11169_4270_1_37 :
    Nat → Real :=
  fun (nb : Nat) ↦ ec11169_4270_1_11 nb

@[reducible] noncomputable def ec11169_4270_1_38 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec11169_4270_1_40 :
    Nat → Real :=
  fun (nw : Nat) ↦ ec11169_4270_1_11 nw

@[reducible] noncomputable def ec11169_4270_1_41 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_4270_1_11 C

@[reducible] noncomputable def ec11169_4270_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec11169_4270_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec11169_4270_1_64 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec11169_4270_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec11169_4270_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec11169_4270_1_113 :
    Real → Real → Real :=
  @ec11169_4270_1_38 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec11169_4270_1_125 :
    Real :=
  ec11169_4270_1_11 ec11169_4270_1_46

@[reducible] noncomputable def ec11169_4270_1_305 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec11169_4270_1_309 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec11169_4874_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec11169_4874_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec11169_4874_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec11169_4874_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec11169_4874_1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 400) (instOfNatNat (nat_lit 400))

@[reducible] noncomputable def ec11169_4874_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec11169_4874_1_76 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec11169_4874_1_77 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec11169_4874_1_92 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec11169_4874_1_99 :
    Real :=
  ec11169_4874_1_13 ec11169_4874_1_40

@[reducible] noncomputable def ec11169_4874_1_108 :
    Real :=
  ec11169_4874_1_13 ec11169_4874_1_36

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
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

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

/-- Which range of speeds. -/
inductive Side
  | fast
  | slow

/-- Displacement `d` in the specified range, with degree `n`. -/
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Slope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α R : Type*} [Ring R]

variable {C : Type*}

local notation "Mat" => Matrix C C R

/-- A displacement on the allowed side. To admit the unit we also allow zero displacement
at degree zero. -/
def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)

/-- The slope support grading. -/
def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup Mat where
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne)
  add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DedekindZeta
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meromorphic continuation of the Dedekind zeta function -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Topology NumberField

noncomputable section

/-- An entire continuation of the pole-removed Dedekind zeta function. -/
structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s

/-- The meromorphic function obtained by restoring the pole at one. -/
def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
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

open Real Filter

/-- Extra digits, as in the paper. -/
def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊

/-- A smaller log-width overhead. -/
def slack (m : ℕ) : ℝ := √(√(log m))

/-- Credit at the start of step `j`: charge errors from that
step to the increment `credit (j + 1) - credit j`. -/
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)

variable {K : Type} [Field K] [NumberField K]

@[reducible] noncomputable def ec81416_4772_1_8 :
    Filter Real :=
  @Filter.atTop Real Real.instPreorder

@[reducible] noncomputable def ec81416_4772_1_11 :
    Real → Real → Real :=
  @Max.max Real Real.instMax

@[reducible] noncomputable def ec81416_4772_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec81416_4772_1_20 :
    Real → Real :=
  fun (C : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C

@[reducible] noncomputable def ec81416_4772_1_31 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Real ec81416_4772_1_8

@[reducible] noncomputable def ec81416_4772_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec81416_4772_1_39 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Real ec81416_4772_1_8

@[reducible] noncomputable def ec81416_4772_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec81416_4772_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec81416_4772_1_68 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec81416_4772_1_69 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec81416_4772_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_80 :
    Real → Real → Real :=
  fun (c : Real) ↦ ec81416_4772_1_68 c

@[reducible] noncomputable def ec81416_4772_1_104 :
    Real → Nat :=
  @Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)

@[reducible] noncomputable def ec81416_4772_1_123 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 :=
  ec81416_4772_1_31 ec81416_4772_1_39

@[reducible] noncomputable def ec81416_4772_1_156 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec81416_4772_1_178 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 :=
  ec81416_4772_1_123 ec81416_4772_1_39

@[reducible] noncomputable def ec81416_4772_1_198 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec81416_4772_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_4772_1_198

@[reducible] noncomputable def ec81416_4772_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_4772_1_76 ec81416_4772_1_202

@[reducible] noncomputable def ec81416_4772_1_262 :
    Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_4772_1_52 ec81416_4772_1_198

@[reducible] noncomputable def ec81416_4772_1_269 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Real ec81416_4772_1_8 :=
  ec81416_4772_1_31 ec81416_4772_1_178 ec81416_4772_1_178

@[reducible] noncomputable def ec81416_4772_1_551 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec81416_4772_1_19 m)

@[reducible] noncomputable def ec81416_4772_1_555 :
    Real → Real :=
  fun (i : Real) ↦ ec81416_4772_1_156 i ec81416_4772_1_34

@[reducible] noncomputable def ec81416_4772_1_556 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_80 c (ec81416_4772_1_19 m)

@[reducible] noncomputable def ec81416_4772_1_557 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.sqrt (ec81416_4772_1_551 m)

@[reducible] noncomputable def ec81416_4772_1_561 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_11 ec81416_4772_1_49 (ec81416_4772_1_551 m)

@[reducible] noncomputable def ec81416_4772_1_571 :
    Real → Nat → Real :=
  fun (i : Real) (m : Nat) ↦ ec81416_4772_1_68 (ec81416_4772_1_19 m) (ec81416_4772_1_555 i)

@[reducible] noncomputable def ec81416_4772_1_572 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_19 (ec81416_4772_1_104 (ec81416_4772_1_557 m))

@[reducible] noncomputable def ec81416_4772_1_573 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_11 (ec81416_4772_1_557 m) ec81416_4772_1_49

@[reducible] noncomputable def ec81416_4772_1_582 :
    Real → Real → Nat → Real :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_68 (ec81416_4772_1_571 i m) c

@[reducible] noncomputable def ec81416_4772_1_584 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_80 c (ec81416_4772_1_572 m)

@[reducible] noncomputable def ec81416_4772_1_592 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_69 (ec81416_4772_1_19 m) (ec81416_4772_1_572 m)

@[reducible] noncomputable def ec81416_4772_1_595 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_68 (ec81416_4772_1_592 m)

@[reducible] noncomputable def ec81416_4772_1_611 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_595 m c

@[reducible] noncomputable def ec81416_4772_1_615 :
    Real → Real → Nat → Real :=
  fun (c C : Real) (m : Nat) ↦ ec81416_4772_1_69 (ec81416_4772_1_611 c m) C

@[reducible] noncomputable def ec81416_4772_1_621 :
    Nat → Real :=
  fun (m : Nat) ↦ @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_4772_1_561 m) ec81416_4772_1_262

@[reducible] noncomputable def ec81416_4995_1_62 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec81416_4995_1_64 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec81416_4995_1_91 :
    Nat → Real :=
  fun (D : Nat) ↦ ec81416_4995_1_64 D

@[reducible] noncomputable def ec81416_4995_1_96 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec81416_4995_1_144 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec81416_4995_1_153 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec81416_4995_1_177 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec81416_4995_1_192 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec81416_4995_1_236 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec81416_4995_1_263 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_267 :
    Real → Real → Real :=
  @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow)

@[reducible] noncomputable def ec81416_4995_1_274 :
    Real → Real → Real :=
  fun (c : Real) ↦ ec81416_4995_1_192 c

@[reducible] noncomputable def ec81416_4995_1_304 :
    Real → Real :=
  @Max.max Real Real.instMax ec81416_4995_1_177

@[reducible] noncomputable def ec81416_4995_1_528 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec81416_4995_1_741 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec81416_4995_1_779 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_4995_1_741

@[reducible] noncomputable def ec81416_4995_1_963 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_4995_1_263 ec81416_4995_1_779

@[reducible] noncomputable def ec81416_4995_1_1049 :
    Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_4995_1_153 ec81416_4995_1_741

@[reducible] noncomputable def ec81416_4995_1_1181 :
    Real → Real :=
  ec81416_4995_1_192 ec81416_4995_1_1049

@[reducible] noncomputable def ec81416_4995_1_2223 :
    Real → Real → Real :=
  fun (c k : Real) ↦ ec81416_4995_1_274 c k

@[reducible] noncomputable def ec81416_4995_1_2228 :
    Real → Real :=
  fun (k : Real) ↦ ec81416_4995_1_528 k ec81416_4995_1_96

@[reducible] noncomputable def ec81416_4995_1_2229 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.log (ec81416_4995_1_64 i)

@[reducible] noncomputable def ec81416_4995_1_2236 :
    Real → Real :=
  fun (k : Real) ↦ Real.log (ec81416_4995_1_2228 k)

@[reducible] noncomputable def ec81416_4995_1_2237 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_304 (ec81416_4995_1_2229 i)

@[reducible] noncomputable def ec81416_4995_1_2242 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.sqrt (ec81416_4995_1_2229 i)

@[reducible] noncomputable def ec81416_4995_1_2253 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.sqrt (ec81416_4995_1_2242 i)

@[reducible] noncomputable def ec81416_4995_1_2256 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_304 (ec81416_4995_1_2242 i)

@[reducible] noncomputable def ec81416_4995_1_2259 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_236 k (ec81416_4995_1_2229 i)

@[reducible] noncomputable def ec81416_4995_1_2273 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_267 (ec81416_4995_1_2237 i) ec81416_4995_1_1049

@[reducible] noncomputable def ec81416_4995_1_2274 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_528 (ec81416_4995_1_2259 i k) ec81416_4995_1_144

@[reducible] noncomputable def ec81416_4995_1_2278 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_267 (ec81416_4995_1_2256 i) ec81416_4995_1_1049

@[reducible] noncomputable def ec81416_4995_1_2286 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ Real.log (ec81416_4995_1_2274 i k)

@[reducible] noncomputable def ec81416_4995_1_2316 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_236 (ec81416_4995_1_2223 c k) (ec81416_4995_1_2253 i)

@[reducible] noncomputable def ec81416_4995_1_2329 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_528 (ec81416_4995_1_2286 i k) D

@[reducible] noncomputable def ec81416_4995_1_2399 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_236 (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2236 k)

@[reducible] noncomputable def ec81416_5232_1_4 :
    Filter Real :=
  @Filter.atTop Real Real.instPreorder

@[reducible] noncomputable def ec81416_5232_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec81416_5232_1_48 :
    Nat → Real :=
  fun (D : Nat) ↦ ec81416_5232_1_19 D

@[reducible] noncomputable def ec81416_5232_1_49 :
    Nat → Real :=
  fun (J : Nat) ↦ ec81416_5232_1_19 J

@[reducible] noncomputable def ec81416_5232_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec81416_5232_1_86 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec81416_5232_1_90 :
    Nat → Real :=
  fun (J : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_5232_1_49 J)

@[reducible] noncomputable def ec81416_5232_1_95 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_5232_1_48 D)

@[reducible] noncomputable def ec81416_5232_1_108 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec81416_5232_1_117 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec81416_5232_1_136 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec81416_5232_1_173 :
    Real → Real → Real :=
  fun (c : Real) ↦ ec81416_5232_1_136 c

@[reducible] noncomputable def ec81416_5232_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_325 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec81416_5232_1_441 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec81416_5232_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_5232_1_441

@[reducible] noncomputable def ec81416_5232_1_492 :
    Real → Real :=
  ec81416_5232_1_136 ec81416_5232_1_441

@[reducible] noncomputable def ec81416_5232_1_520 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_5232_1_175 ec81416_5232_1_460

@[reducible] noncomputable def ec81416_5232_1_1116 :
    Real → Real :=
  fun (i : Real) ↦ ec81416_5232_1_325 i ec81416_5232_1_59

@[reducible] noncomputable def ec81416_5232_1_1119 :
    Real → Real → Real :=
  fun (c k : Real) ↦ ec81416_5232_1_173 c k

@[reducible] noncomputable def ec81416_5232_1_1120 :
    Real → Real :=
  fun (k : Real) ↦ ec81416_5232_1_325 k ec81416_5232_1_59

@[reducible] noncomputable def ec81416_5232_1_1122 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_325 i J

@[reducible] noncomputable def ec81416_5232_1_1123 :
    Real → Real :=
  fun (m : Real) ↦ ec81416_5232_1_325 m ec81416_5232_1_86

@[reducible] noncomputable def ec81416_5232_1_1142 :
    Real → Real :=
  fun (k : Real) ↦ Real.log (ec81416_5232_1_1120 k)

@[reducible] noncomputable def ec81416_5232_1_1144 :
    Real → Real :=
  fun (m : Real) ↦ Real.log (ec81416_5232_1_1123 m)

@[reducible] noncomputable def ec81416_5232_1_1158 :
    Real → Real → Real :=
  fun (i m : Real) ↦ ec81416_5232_1_136 m (ec81416_5232_1_1116 i)

@[reducible] noncomputable def ec81416_5232_1_1162 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_325 (ec81416_5232_1_1144 m) D

@[reducible] noncomputable def ec81416_5232_1_1182 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_136 m (ec81416_5232_1_1162 D m)

@[reducible] noncomputable def ec81416_5232_1_1231 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_117 (ec81416_5232_1_1182 D m) (ec81416_5232_1_1142 k)

@[reducible] noncomputable def ec81416_6656_1_5 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec81416_6656_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec81416_6656_1_8 :
    Real → Real → Real :=
  @Max.max Real Real.instMax

@[reducible] noncomputable def ec81416_6656_1_36 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec81416_6656_1_37 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec81416_6656_1_60 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec81416_6656_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_64 :
    Real → Real → Real :=
  fun (C : Real) ↦ ec81416_6656_1_60 C

@[reducible] noncomputable def ec81416_6656_1_102 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real (@AddSemigroup.toAdd Real Real.instAddSemigroup))

@[reducible] noncomputable def ec81416_6656_1_103 :
    Real → Nat :=
  @Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)

@[reducible] noncomputable def ec81416_6656_1_173 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec81416_6656_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_6656_1_173

@[reducible] noncomputable def ec81416_6656_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_6656_1_63 ec81416_6656_1_179

@[reducible] noncomputable def ec81416_6656_1_212 :
    Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_6656_1_36 ec81416_6656_1_173

@[reducible] noncomputable def ec81416_6656_1_398 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.log (ec81416_6656_1_6 i)

@[reducible] noncomputable def ec81416_6656_1_399 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.sqrt (ec81416_6656_1_398 i)

@[reducible] noncomputable def ec81416_6656_1_412 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_60 (ec81416_6656_1_399 i)

@[reducible] noncomputable def ec81416_6656_1_414 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_8 ec81416_6656_1_37 (ec81416_6656_1_398 i)

@[reducible] noncomputable def ec81416_6656_1_418 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_412 i ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_421 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_6 (ec81416_6656_1_103 (ec81416_6656_1_399 i))

@[reducible] noncomputable def ec81416_6656_1_424 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_8 (ec81416_6656_1_399 i) ec81416_6656_1_37

@[reducible] noncomputable def ec81416_6656_1_430 :
    Real → Nat → Real :=
  fun (C : Real) (i : Nat) ↦ ec81416_6656_1_64 C (ec81416_6656_1_399 i)

@[reducible] noncomputable def ec81416_6656_1_445 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_60 (ec81416_6656_1_421 i)

@[reducible] noncomputable def ec81416_6656_1_452 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6656_1_445 i ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_470 :
    Nat → Real :=
  fun (i : Nat) ↦ @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec81416_6656_1_414 i) ec81416_6656_1_212

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_EulerFactors
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt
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

/-- Hecke part of Corollary 1.2. -/
def HeckeCriticalStrip : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L

/-! ## Artin -/

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Product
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

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_Approx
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

/-! ### Fractional ideals and radii -/

open FractionalIdeal

-- Name with no local notation involving section variables.
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_RelativeLemmas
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

section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous

lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh

end norm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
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

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

section Instances

variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]

instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv

end Instances

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Relative
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative Galois groups

Group-centric wrappers for extensions of algebraic subfields of the
complex numbers. For `K ≤ L` and `(GKrel K L).Normal`, use
`GK K ⧸ GKrel K L` to reason about the relative group; to access
the natural action on the bigger field turn on `letI := incAlg h`
and use `galRelEquiv`.
-/

section
noncomputable section


namespace OAI.NumberTheory.Transcendence

open IntermediateField Topology

variable {K L M : IntermediateField ℚ ℂ}

/-- Ring-hom inclusion. -/
abbrev inc (h : K ≤ L) : K →+* L := (inclusion h).toRingHom

/-- Algebra structure of an inclusion. -/
abbrev incAlg (h : K ≤ L) : Algebra K L := (inc h).toAlgebra

lemma tower_inc (h : K ≤ L) (h' : L ≤ M) :
    letI := incAlg h; letI := incAlg h'; letI := incAlg (h.trans h')
    IsScalarTower K L M := by
  let := incAlg h; let := incAlg h'; let := incAlg (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_LFunction_Galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Galois extension transport

Rename a finite Galois extension across field isomorphisms, matching
places, inertia and arithmetic Frobenius. In particular this lets us
move external Artin data to subfields of ℂ without changing Euler factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence.Arith

variable (k l K L : Type) [Field k] [Field l] [Field K] [Field L]
  [Algebra k l] [Algebra K L]

/-- Identify two field extensions. -/
structure Square where
  bot : k ≃+* K
  top : l ≃+* L
  comm : (algebraMap K L).comp bot.toRingHom = top.toRingHom.comp (algebraMap k l)

namespace Square

variable {k l K L} (e : Square k l K L)

/-- Identify Galois groups. -/
def gal : Gal(l/k) ≃* Gal(L/K) :=
  letI : Algebra k K := e.bot.toRingHom.toAlgebra
  letI : Algebra k L := ((algebraMap K L).comp e.bot.toRingHom).toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : l ≃ₐ[k] L := { e.top with commutes' := DFunLike.congr_fun e.comm.symm }
  f.autCongr.trans (AlgEquiv.extendScalarsHomOfSurjective e.bot.surjective)

open RingOfIntegers

end Square

open OAI.NumberTheory.Transcendence

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local interpolation kernels for the marginal bound

Let `L` (old) and `M` (added) be signal families on X.
To realize the marginal degeneration we need, for each n,
local factors (depending also on a degeneration parameter t):

* `center`: depends on original n-tuple x, fresh m-tuple y, and
  replacement n-tuple u, of labels in X.
* `old` at signal `L i`: depends on `L i` of x and of y, and a
  dedicated output index `o i`.
* `added` at signal `M j`: depends on `M j` of y, and a dedicated
  output index `p j`.

Summing out y, for t ≠ 0 their product must yield polynomial
values in t. At zero the polynomials must give the indicator
that the output indices are the old signals of u and the added
signals of x, i.e., the desired copies.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]

open scoped Classical in
/-- A kernel as in t:marginal, witnessing degeneration
with m fresh inputs for n originals. -/
structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_WittPacking
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e

section Naturality

variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)

def via (g : WittVector q R →+* S) (f : W R → S)
    (h : ∀ x, f (truncate e x) = g x) : W R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]

/-- Apply a homomorphism coefficientwise in truncated Witt vectors. -/
def map (f : R →+* S) : W R →+* W S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)

@[simp]
theorem coeff_map (f : R →+* S) (x : W R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl

variable (q e) in
/-- Truncated Teichmüller. -/
def teich : R →*₀ W R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp

@[simp]
theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]

end Naturality

/-! ## A basis lifted from characteristic q -/

/-! ## The grid seen in a fixed algebraically closed field -/

/-- A Witt grid encoding n-tuples. -/
structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  /-- The `q^n`-element scalar grid. -/
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  /-- Encode a prime-power n-tuple as one truncated Witt vector. -/
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_MatrixApprox_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

/-- A change of coordinates carrying columns indexed by `n` to columns indexed by `m`. -/
structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord

attribute [simp] mat_inv inv_mat

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

/-- Affine Vandermonde, rectangular with arbitrary row labels. -/
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

open Classical in
/-- Lagrange interpolation matrix. -/
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

/-- Turn a vector of bounded exponents into a multiexponent. -/
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

local notation "n" => Fintype.card ι

section
variable [Field K]

open Classical in
/-- Fundamental polynomials for interpolation on the grid. -/
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin n, monomial (toExp e) (∏ b : B, lagrange n (z b) (e b) (i b))

end

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_WittInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e
local notation "G" => ZMod (q ^ e)

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

/-- Indicator of zero on the `q^n` grid (for n > 0). -/
def sel (n : ℕ) (x : W R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))

variable {A I : Type}

open MvPolynomial hiding map

/-- Encode an n-tuple of labels, componentwise. -/
@[expose]
def Grid.vec (g : Grid q e n F) (y : Fin n → A → G) (j : A) : W F :=
  g.enc (fun i => y i j)

open OAI.NumberTheory.Transcendence.Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_SeriesBlocks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false
noncomputable section
open Function

variable {σ τ R : Type*}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

/-- Glue two multi-indices. -/
def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl

@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl

lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp

open Finset in
lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']

  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]

section
variable [CommSemiring R]

def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f

/-- Two blocks of variables, with the first block outermost. -/
def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]

@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl

@[simp] lemma coeff_sumEquiv_symm (f : MvPowerSeries σ (MvPowerSeries τ R)) (i j) :
    coeff (sumIndex (i, j)) (sumEquiv.symm f) = coeff j (coeff i f) := by
  rw [← coeff_sumEquiv, AlgEquiv.apply_symm_apply]

@[simp] lemma sumEquiv_C (x : R) : sumEquiv (σ := σ) (τ := τ) (C x) = C (C x) := by
  simpa [MvPowerSeries.algebraMap_apply] using (sumEquiv (σ := σ) (τ := τ)).commutes x

@[simp] lemma renameEquiv_C (e : σ ≃ τ) (x : R) : renameEquiv R e (C x) = C x := rename_C ..
@[simp] lemma renameEquiv_X (e : σ ≃ τ) (i) : renameEquiv R e (X i) = X (e i) := rename_X ..

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Split
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a block of power-series variables (right block outermost)

A version of `sumEquiv` useful for extracting coefficients
in fresh variables added to an existing system. Includes a pure-tensor
coefficient rule over a commutative semiring.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ R : Type*} [CommSemiring R]

/-- Collect the fresh variables on the outside. -/
def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv

@[simp] lemma sumEquivRight_C (r : R) :
    sumEquivRight (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  simp [sumEquivRight]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Slices
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translating a block of variables

We derive the coefficient identity for Bose row translation.
Slice a series in variables `X ⊕ Y` by `Y`-degree. Each slice is a
monomial over `K⟦X⟧`. We translate the `Y` variables of each slice and add
back up (requiring coefficientwise convergence). Coefficients use
the polynomial Hasse calculus.

* `HasShift` says that the translated slices of a series sum to another
  series.
* `HasShift.coeff_formula` is the identity with binomial multipliers.
* `HasShift.of_poly` is the case of a `Y`-polynomial with arbitrary shifts.
* `HasShift.of_continuous` works on any series, given a continuous ring
  hom realizing the shift (e.g., formal-series substitution).

In applications `K` will have the discrete topology here, regardless
of any analytic prices; the resulting coefficient sums are finite.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {K X Y : Type} [CommSemiring K]

/-- Include `Y`-polynomials into series. -/
def embed :
    MvPolynomial Y (MvPowerSeries X K) →+* MvPowerSeries (X ⊕ Y) K :=
  sumEquivRight.symm.toAlgHom.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom

/-- Coefficient series at given `Y` degree. -/
def slice (F : MvPowerSeries (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPowerSeries X K :=
  coeff e (sumEquivRight F)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Data
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison parameters

In the chapter "Frobenius and the pressure of a product", the phase argument
has a marker variable. We implement its accounting with an actual element of the
priced field at the desired valuation. In addition to the root `pi`, we adjoin
a root `s` with valuation `-(p-1) / p²`. The phases used will all have exponents with
zero constant term in the rows. Thus the exponential weight is well-defined over `K`
as a formal series **in the rows alone**, with no formal marker.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Parameters held fixed in a local comparison.

`R` is the coefficient ring of the Bose system; `K` the priced field. Images of
`φ` will be assumed integral for all prices considered.
The constant `c` relates the thermal parameter `c/t` to profile scale `t`.

We leave charges/prices themselves out of the datum, to obtain estimates uniform
over all admissible prices. -/
structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

/-- Unit of lowering `β_p` (in rescaled coordinates). -/
def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p

/-- Unmarked exponential coefficient `c_j`. -/
def coeff (j : ℕ) : K := D.pi ^ j / j.factorial

section
variable [CharZero K]

/-- Formal series `exp(π S^n X)`. -/
def exp (n : ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Sides
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/-! ## Diagonal maps -/

section

variable (n : ℕ)

/-- `(π s^n)^k/k!` -/
def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k

/-- `(-π s^n)^j/j!` -/
def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j

end

/-! ## Comparing arrays -/

open MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Integral
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral series for an absolute value
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MvPowerSeries

variable {K σ : Type*} [Field K]

/-- Coefficients integral for `v`. -/
def IntegralSeries (v : AbsoluteValue K ℝ) (x : MvPowerSeries σ K) : Prop :=
  ∀ d, v (coeff d x) ≤ 1

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Paired
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pressure invariances on paired rows

On the paired system (`u,v` at `A,B`, tap of `u` at `J`), pressure
is invariant under:

* translating `u,v` in the weight by signals tapped at the requisite
  pairs;
* scaling `u,v` in the weight accompanied by the corresponding
  intercept adjustments.

Together these will allow translating by **scaled** signals,
accounting for the scales by taps at improved intercepts.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

variable {R K L X : Type}
  [CommRing R]
  [Field K]
  {t : ℝ}

section Scale

/-- Scaling factors for the paired rows. -/
@[expose]
def factors (a b : K) : X ⊕ Bool → K :=
  Sum.elim (fun _ => 1) (fun i => cond i b a)

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Valuation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Legendre estimates for local comparison

We state the bounds on **logarithmic charges** used in mask exchange. Uniformity
about which place lies over the prime is important here: the hot price (including
the absolute value) may vary with `t`, with our control coming entirely from its value
on the rational integer `p`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

variable [hp : Fact p.Prime]

/-! ## Legendre defect -/

/-- The digit sum divided by `p-1`, in charge units. -/
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

/-! ## Charges of the roots and exponential -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Limit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

/-- The ring laws hold eventually for each pair of elements. -/
structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]

end Model

/-- The limiting absolute value is correct eventually, on each element. -/
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

/-- Every number field in A embeds eventually. -/
def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e

end Tower

namespace Tower

open scoped Classical

/-- Similar to `Stage` in `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`, also keeping i. -/
structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field

attribute [local instance] Stage.fd

instance instNonemptyStage : Nonempty Stage := by
  have := adjoin.finiteDimensional (IsIntegral.of_pow (n := 4) (by norm_num)
    (by rw [Complex.I_pow_four]; exact isIntegral_one) : IsIntegral ℚ Complex.I)
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩

instance instPreorderStage : Preorder Stage := Preorder.lift Stage.field

def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩

instance instIsDirectedOrderStage : IsDirectedOrder Stage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩

def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0

instance instNumberFieldSubtypeComplexMemSubfieldToSubfieldRatField (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd

end Tower

open Tower

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

namespace Wires

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

end Wires

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

namespace Profile

variable {X Y : Type}
  [Finite X]
  [Nonempty X]
  [Finite Y]
  [Nonempty Y]
  {T : X → ℂ}
  {U : Y → ℂ}

/-! ### Selector scaling -/

lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)

/-! ### Sharp sum bounds -/

lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num

variable {I : Type} [Fintype I] {n : ℕ}

abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

section

variable {K : Type}
  [CommSemiring K]
  {I : Type}
  [Fintype I]

namespace Push

variable {X Y : Type}
  [Fintype X]
  [Fintype Y]
  {T : X → K}
  {U : Y → K}

lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]

end Push
end

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Direct
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type}
  [Field K]
  {v : AbsoluteValue K ℝ}

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_Eigenvector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

The trick used here: impose the closed tests “shift by x is ≥ scalar
b throughout, or is ≤ throughout”. To add such a test, pass to
Cesàro sums of iterates (shifted and divided by b), and normalize.
Commutation preserves older tests. If normalizers before division
tend to infinity, compactness gives the ≥ side; otherwise we get ≤.

Requesting ≥ for a single target shift at all growth rates seen
infinitely often from a given input, then adding the tests for all
shifts, gives a common eigenvector realizing (at least) those rates.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/-- A closed half-test. -/
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

/-- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Hull
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

/-- Prices from all decompositions. -/
def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}

/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def hull (f : A → ℝ) (x : A) := sInf (offers f x)

lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩

lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩

variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf

lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _

lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩

lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)

lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)

lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩

lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩

lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)

lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)

lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Joint_Coupling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function Filter Topology
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Joint_Exterior
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior apparatus

Matrices of creation and contraction, with their signed commutation
identity. We also choose an exterior degree by optimizing log dimension
minus a linear functional.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
end Signs

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]


lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Choose exterior degree `b + 1` so the two adjacent log dimensions have the
given supporting slope. This is the exact one-sided form of the asymptotic
`r:exteriorlevel` (both upper bounds needed, neither lower bound needed).
Compare `relocation_level_bounds` in
`OAI/LinearAlgebra/SpectralBooks/Levels.lean`, also with exact upper bounds;
since here we only need these one-sided bounds with an interior shift, we
give a shorter proof via finite maximization rather than explicit floors. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Joint_Cut
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GaussianAbsolute
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

/-! ### Cap construction -/

namespace Frame

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

end Frame

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Movement
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor

variable {S I K X Y : Type}
  [Field K]
  [Finite X]
  [Finite Y]
  {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ}

lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_CompactSelection
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X]

/-- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

/-! ## Additional lemmas -/
open MvPolynomial

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_PowerSpan
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.

Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.
-/

section
namespace OAI.NumberTheory.Transcendence

section
variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

namespace Tensor

variable {ι K : Type} [Field K]

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow, tpi]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh

end Tensor
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Dual_Symmetric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span compression for symmetric tensors; Zariski price lemma

Tensors here are just arrays of coefficients indexed by words. We need
the usual facts on symmetric tensors (invariants, not coinvariants):
dimension grows polynomially with degree, and they are spanned by pure
powers over an infinite field.

This gives span compression, and the Zariski price lemma via the block
criterion. We use the Zariski power-span argument from the November
release of OpenAI, and the same histogram idea as in
`OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean`, here for general
symmetric tensors (not necessarily presented as combinations of pure powers).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)

theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'

section Linear
variable [Field K]

def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le

open MvPolynomial

end Linear

open Filter

variable [Finite I]

/-- Span compression at arbitrarily small rate. -/
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would admit inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-! ### Specializing a Laurent weighting -/

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

abbrev Label (q : ℕ) := Fin q × Fin q

/-- A position on a line determined by a label. -/
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val

abbrev Track (n q : ℕ) := Fin ((n+2)*q)

def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩

abbrev Scene (n q : ℕ) := Fin (n+1) → Label q

/-- Nonzero entry of the wire restriction. -/
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)

/-- Total slope equals final minus initial position. -/
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring

/-- Penalty via local terms. Last two terms are boundary terms. -/
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))

theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring

theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp

variable (f : Fin (n+1) → S)

def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

/-- Semiperimeter of a polygon. -/
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2

theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)

/-! ### Short polygons -/

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Mask
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal mask

To add one point `c` to a shared label, at the same time we want to
extract an independent wire between `a` and `b` (two existing points).
Think of the mask as having five ports: at `a` an old label value
and a wire endpoint, similarly at `b`, at `c` the new label value.

When the two old labels agree, it tests that the new one also agrees,
and that wire endpoints agree. We allow arbitrary Boolean values of
the mask otherwise.

We prove an economical realization: encode ports by integer vectors.
Use a linear and a quadratic constraint, each a zero-sum of functions of
local data. Quadratic testing forces a squared norm to vanish.
Via finite Fourier expansion, pay asymptotically at most
the triangle cost times bits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Cap

namespace Code

abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)

variable {k m : ℕ}

def entry (x : Vec k m) (i : Fin k) : ℤ := x i

lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega

def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))

def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))

def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))

lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]

  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp

    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp

lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]

  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)

end Code

end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

namespace Reso

variable {p q b c : ℝ}
  {J : Type}
  [Fintype J]
  [DecidableEq J]

abbrev ints := (Int.castRingHom ℂ).range

/-! ### Reduction to wires -/

end Reso

open Reso

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Relay
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From wire tightness to shared-label tightness

Use the planar geometry relay construction of
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade` (also the source of some of the code).
These relays have controlled TP cost for their kernels. As the
kernel entries are integers, they are both defined over our subfield
and locally integral; hence for a price below cost we have
`p(kernel) ≤ H(kernel) ≤ TP bound`.

The relays imply (for wire-tight prices) that the slack of a shared
label cannot decrease along a cap chain. By the planar geometry, it
can then be bounded above by the slack of a wire plus arbitrarily
little, as in the cited file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap

variable {K : Subfield ℂ}
  {v : AbsoluteValue K ℝ}

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable {x y : ℝ}

variable (I : Type)
  [Fintype I]
  [Nonempty I]

omit [Nonempty I] in
lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ log_two.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Gauge_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic gauges

Elementary norm and determinant-cost formalism common to

* the adelic estimates in the growing-cover argument (Paper 1 §R),
* the Minkowski arguments for number fields (in particular Paper 6).

We work on finite-dimensional vector spaces over a field with a system
of absolute values and product formula. Two important instances:

* places of a number field (local degrees, natural logs);
* all local embeddings of an algebraic extension of ℚ, using an integration
  functional, to avoid fixing fields of definition.

Both norms and local determinant costs are defined on the space over the
base field itself, **without** extending scalars to completions.

No inner products, lattices, or measures on the vector spaces are needed to
define the costs here. This is a technical adaptation for proofs of estimates
and is not how targets such as subspace-theorem conclusions are defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

/-- A family of absolute values; `P` determines `K`. -/
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  /-- Normalized absolute values. -/
  abv : P → AbsoluteValue K ℝ
  /-- Mark the archimedean places. -/
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  /-- Weighted sum (or integral); used on light functions only. -/
  mean : (P → ℝ) → ℝ
  /-- Class of functions on which we integrate. -/
  light : (P → ℝ) → Prop

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Class of functions on which we integrate. -/
abbrev Light (f : P → ℝ) : Prop := System.light f

/-- A cost paid at infinity only. -/
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0

/-- The mean is positive and linear (on light functions). Product formula.
Only needed in proofs, not definitions; in particular local results do not
require this class. -/
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f

/-! ## Gauges -/

/-! ## Constructions -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]

@[gcongr] lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-- Handy packaging. -/
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Height_Arithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic tools for the height obstruction

* `rescale`: make a tensor integral while respecting given constraints
  on the absolute value of the scaling factor at each infinite place,
  as long as we have room in the mean. Application of Minkowski.
* `glue`: given local approximations to a fixed tensor, produce a
  simultaneous approximation as a linear combination of those. CRT.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {K X : Type} [Field K] [NumberField K] [Finite X]

/-- Field-dependent additive cost for `rescale`. -/
def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Height_Amp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable {K X : Type} [Field K] {n : ℕ}

def count (f : Fin n → Bool) : ℝ := ∑ i, cond (f i) (1 : ℝ) 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_BandOps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

section Div

variable {k : ℝ}
  (hk : 0 < k)

include hk in
lemma div_inj :
    Function.Injective (fun i : ℝ × ℝ => (i.1 / k, i.2 / k)) := by
  simp [Function.Injective, div_left_inj' hk.ne']

end Div

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Dirichlet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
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

/-- The residue function `r` of a prime-weight Dirichlet series in
the half-plane of interest. More precisely, we exhibit a meromorphic
continuation `F` with at most simple poles. At poles `F` returns the
regular part (constant term); this convention is convenient for
taking linear combinations. -/
def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))

open scoped Classical in
/-- Analytic properties of prime weights. The main term on the
boundary is normalized here with the field degree `d`. -/
structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_Tauberian
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Tauberian lemma by Fourier testing

We will already have a Chebyshev bound, so use an elementary version
for bounded functions `f`. If the Laplace transform extends continuously
to the closed right half-plane, convolutions against kernels with compact
Fourier support (and some regularity) tend to zero. Use a nonnegative
kernel and the slow decrease hypothesis to conclude.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap

/-! ### Kernel -/

structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t

/-! ### Abel limit -/

structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t

def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)

namespace Data
include d

variable (p : Pair)

def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)

/-! ### Unsmoothing -/

end Data

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter MeasureTheory
open scoped Topology
open Real (log exp)

@[expose] def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _

/-- The boundary hypothesis for bounded weight `m`. -/
@[expose] def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))

namespace Tauberian

def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val

structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C

namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w

def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t

def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m

def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))

end Tauberian.Weight

/-- Normalization chosen so no prior rational prime number theorem needed. -/
@[expose] def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_ChebotarevProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chebotarev lower bound from the prime-weight analytic input

Use the Wiener–Ikehara style theorem already in `OAI.NumberTheory.Transcendence` to get
the asymptotic for partial sums with weight `p * w p`. We need only the
lower-bound consequence of partial summation, so we subdivide into
short logarithmic intervals and estimate the factor `1 / p` from below.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT

namespace ChebAux

variable {w : Nat.Primes → ℝ} {a b t s : ℝ}

def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊

structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)

end ChebAux

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Coord
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

variable (K : Type*) [Field K] [NumberField K]

def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv

/-- A fixed cost for switching between integral coordinates and embeddings. -/
def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Gaussian_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian kernels

The real-space density and the contour-shift kernel for variance `v`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

variable {v : ℝ}

/-- Centered Gaussian density of variance `v` (for `v > 0`). -/
def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)

/-- Kernel paired with the prime Dirichlet series. -/
def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)

open Complex (I)

/-! ## Smoothing an interval -/

def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)

def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Gaussian_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential rates for the Gaussian argument

`T` is the logarithm of the prime scale; variance is `c*T`.
We work uniformly for `t` close to `T`, within relative `2*δ`.

With variance parameter `c` sufficiently small compared to `δ^2`
and rectangle height sufficiently large compared to `1/√c`, we can
truncate **both** in prime-log space (outside a very narrow window)
and in frequency space (even at fixed height). Both tail estimates
are arranged so we can use absolute convergence on the line at 2.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- A common (loose) rate for errors before summing over primes or contour pieces. -/
def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)

structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Gaussian_Mellin
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian inversion on a line of absolute convergence

Here `w` already includes the analog of `log p / p`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

open Complex (I)

/-- Integral along the full vertical line at 2. -/
def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)

def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)

/-- Series of absolute values along the right edge. -/
def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Rectangle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residues on a rectangle

The boundary integral is normalized by `1 / (2πi)`.
-/

set_option autoImplicit false
section
noncomputable section
open scoped Real Topology
open Complex Set Filter MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

def xy (x y : ℝ) : ℂ := x + y * I
@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

def verticalEdge (f : ℂ → ℂ) (x c d : ℝ) : ℂ :=
  (∫ t in c..d, f (xy x t)) / (2 * π)

def horizontalEdge (f : ℂ → ℂ) (y a b : ℝ) : ℂ :=
  (∫ t in a..b, f (xy t y)) / (2 * π * I)

def boundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  verticalEdge f b c d - verticalEdge f a c d + (horizontalEdge f c a b - horizontalEdge f d a b)

def closedRect (a b c d : ℝ) : Set ℂ := (uIcc a b) ×ℂ (uIcc c d)
def innerRect (a b c d : ℝ) : Set ℂ := (Ioo a b) ×ℂ (Ioo c d)

variable {f g : ℂ → ℂ} {a b c d x y : ℝ}

def edges (a b c d : ℝ) := closedRect a b c d \ innerRect a b c d

end OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Gaussian_Contour
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shift over a fixed finite rectangle

Uses `Rectangle.residues`. The only global bound on the
meromorphic input we use is on the line at 2, automatic from
absolute convergence there. On the compact rectangle boundary a
bound is also automatic, because we use pole-free edges.

The rectangle is chosen separately (common across a finite family
of prime weights). It does not vary with logarithmic scale `T`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- The rectangle with left edge at `a`, right at 2, height from
`-H` to `H`. `S` includes all poles there with nonzero residue; we
also allow dummy points of zero residue. -/
structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))

open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Gaussian_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian finite-height explicit formula (specification)

The form needed for the prime excess lemma (Chapter 2). Compared with
the global explicit formula of the paper, we:

* use a rectangle of fixed, sufficiently large height instead of
  crossing all the zeros; variance grows like log of prime scale so
  even losses on horizontal segments are exponentially small;
* work with a Dirichlet series already omitting higher prime powers;
  we need meromorphicity only to the right of 1/2;
* only state a lower bound, with loose constants, after truncating on
  the prime side.

No zero-counting estimate, growth condition at infinity, or even
separation estimate for poles is needed: all poles crossed are from
one finite set.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter
open scoped Topology ComplexConjugate

/--
Finite explicit formula used to detect an off-line pole.

`w` is a family of real prime weights (including the analogue of
`log p / p`), `r` a family of residue functions on the half-plane
strictly right of 1/2.

Given one pole `ρ` of one of these series, bounded away from the
critical line, we pick a common finite set of poles `S` (strictly
inside the strip) including `ρ`, stable by conjugation. Repeated
poles across the family are allowed.

`T` is the logarithmic prime scale, `u` the log dilation, `c*T`
the variance, `b` the period on log scale. `W` is the smoothed
log-interval weight from the paper; only nonnegativity, a Lipschitz
bound and an upper bound for its periodization are used downstream.
`A` can be taken as the transform of the unsmoothed interval.
-/
def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Mesh
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
A fine mesh on a logarithmic circle, used to realize approximate periodic partitions. In
preparation for trimming every lifted cell, we choose the cuts so as to disperse the boundary
losses for any translation of a given separated sample (here, shifted logarithms of primes).
This is a slight variant of the randomized cut perturbation in the manuscript. Only the lifts
of the cells have to be "random," and we can realize the bounds via exponential moments.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset

noncomputable section

section

/-- A near-uniform mesh on `[0, B]`. -/
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))

namespace Mesh

variable {B : ℝ} {N : ℕ} (g : Mesh B N)

def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B

def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B

end Mesh

end

variable {B : ℝ} {N : ℕ}

/-- Every translate has at most one sample within `3 * δ` of a left endpoint in a
fixed period. -/
@[expose] def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Numerics
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Parameters for finite sampling at prime scale `X = m² b^100` and period `B`.

* Sample: relevant primes in `[X/b², X b²]`. Size at most `U = X b²`; log separation
  at least `1/U`; individual weight at most `M = b³/X`.
* Mesh: `n = X b^4` cells, log-trim `δ = 1/m^32`. Width smaller than sample separation,
  so the score in a lifted cell (sum of weights on that cell) is still bounded by `M`.
* Hoeffding step: exponential tilt `m`, error `(b/m)/2`. We have `n (m M)^2 = b^(-90)`,
  so the error contributes `b/2` to the exponent against a negligible second moment cost
  and `O(log m)` log-cardinality of the net.

We collect numerical requirements and check monomial comparisons by logging both sides.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real Filter

/-- Requirements of the finite sampling argument. -/
structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  -- to ensure the weight bound
  log_bound : log U ≤ b
  -- periods and lifts
  window : 4 * B ≤ log b
  -- width narrower than sample spacing
  width : 2 * (B / n) < 1 / U
  -- deterministic dispersion of boundary losses
  spaced : 6 * δ < 1 / U
  room : n * (U * U) * (18 * δ) ≤ (B / n / 2) / n
  -- Hoeffding and net
  tilt : m * M ≤ 1
  union_bd : 2 * log b / δ + 1 ≤ exp (m * (b / m / 2) - n * (m * M) ^ 2)
  -- combined boundary and Lipschitz error
  errors : 2 * log b / B * M + U * (M * (2 * (B / n))) ≤ b / m / 2
  -- bands
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3


end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Sampling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Rounding smoothed excess for a finite separated sample. See manuscript lines 920–1011.

* Take a fine mesh on the log circle of circumference `B`, much finer than sample spacing.
* Choose one lift per mesh cell. Use probabilities suggested by `W`, so that a sample point
  with shifted log coordinate `y` in an inner window belongs to the chosen cells with
  probability at least `W y` up to a small Lipschitz error.
* We actually count membership in the **trimmed** cells. The mesh has been chosen to
  prevent simultaneous losses to boundary strips (in each period).
* With a fixed shift, each cell contributes at most the maximum sample weight. Use exponential
  moments to round the lift choices simultaneously for a net of shifts; this is only a loss
  logarithmic in the net size in the exponent of the concentration estimate.
* Transfer to all shifts by relaxing the trim.

The quantitative parameters differ slightly from the manuscript. In particular, our number
of cells will be closer to the sample size, so the crude score bound per cell already gives
the needed concentration (no extra argument for independence at spaced sample points).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

/-! ## Periods available in the outer window -/

namespace Mesh

/-! ## Expected score estimate -/

/-- Score in one lifted cell at trim `r` and shift `t`. -/
@[expose] def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0

/-! ## Rounding and transfer from a net -/

end Mesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Select_Dominance
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dominant exponential

Selection sublemma for a:weighted in the manuscript (dominance and phase part). We work with a
*finite* list of terms
`C g z * exp((z-1)(T-u) + (c T / 2)(z-1)^2)`,
indexed by `z ∈ S`. `T` is large, `u` can vary in `[0, radius * T]`, and `g` is a choice.
At one distinguished `z`, the real part of the exponent at `u=0` exceeds a target.

Real exponents completely order the terms (up to conjugation) for generic `u/T`. Here we use
generic `u/T` rather than generic `c`, so that there is no difficulty if the selection of
the finite list `S` depends on `c`. Thus on an interval of `u/T` we have uniform strict
dominance by a single `z` (possibly paired with its conjugate), exceeding the target.
Then by choosing `g` we can get positivity of the leading contribution (and hence of
the whole sum) on a regularly spaced family of intervals of `u`. For a real leader
we use that its amplitudes `C g z` can't all have negative sign.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

noncomputable section

open Filter Real Set Topology
open scoped ComplexConjugate

/-- Exponent in the explicit formula. -/
@[expose] def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  (z - 1) * (T - u) + c * T / 2 * (z - 1) ^ 2

/-- Real part of the exponent divided by `T`, as a function of `u/T`. -/
@[expose] def score (c : ℝ) (z : ℂ) (v : ℝ) : ℝ :=
  (z.re - 1) * (1 - v) + c / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Select_Proof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted excess via a dominant pole

We apply the dominance lemma from `Primes.Select.Dominance` to the finite
Gaussian explicit formula. The quantitative parameters are tailored to the
integer scales of `Primes.Scale` and to the subsequent rounding step.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Selection

noncomputable section

open Filter Real Set Topology

/-! ### The exponents

Take `δ = 50 / (2 J + 100)`, so at log scale `T = log(m^2 b^100)`,

* `δ T = 50 log b`,
* `log m = (1/2 - δ) T`.

This allows log dilations in `[0, log b]` and a cutoff radius of
`(log b)/2` in the finite explicit formula. With this choice the
dominant contribution from the pole set can exceed both the error
term and the excess margin `2 b / m`.
-/

def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)

/-! ### Producing a band -/

end
end Selection

open Selection Filter Real Set Topology

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Rational
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rational specialization of the Dedekind critical-line theorem -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

/-- The pole-removed Dedekind zeta function of every number field is entire,
has nonzero value at one and satisfies the extended Riemann hypothesis.
The right half-plane equality determines the entire function uniquely. -/
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)


end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

/-- Permuted vector `b` for reveal. -/
def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistTag
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tagging a family of tensors

Here a “tag” is simply a branch label copied to a set of controls, as in
`TensorRate.stamp`; it has nothing to do with the tags of the arithmetic
bound.

We set up calculus for such tensors. We will use this representation for
twists (tag = choice of permutation) as well as controlled vectors: at each
tag value there is an ordinary tensor (the payload). This is useful e.g. for
products: combine payloads and pair the tags.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Classical

variable {K S B X Y I J : Type} [Field K]

/-- Tagged tensor coefficients. `t i` is the payload tensor of branch `i`; append copies of
`i` indexed by `B`. -/
def tag (B : Type) (t : I → X → K) : X × (B → I) → K :=
  fun z => ∑ᶠ i, if z.2 = fun _ => i then t i z.1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Two outputs:
* Kirszbraun for wire metrics. This also extends auxiliary constraints.
* A non-tree wire metric yields the Euclidean plane.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- We work with closed sets of distance matrices and therefore state
conditions as predicates on arbitrary matrices of reals. -/
abbrev Distance (I : Type) := I → I → ℝ

variable {I J : Type}

/-- Pull a distance matrix back to an arbitrary list of sites. -/
def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)

/-- The pseudometric condition, as a predicate on distance matrices. -/
structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- A point a fraction of the way from a to b. -/
def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b

/-- Metric conditions obtained from wire prices. -/
structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  /-- Joint convexity of distance (Busemann convexity). -/
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  /-- The numerical inequality from the shifted crossing. A replacement
must pay the cost of two wires in at least one of its two layouts. -/
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')

/-- Abstract family of finite pseudometrics, with insertion of intermediate
points and the laws from wire prices. -/
structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

open Filter Topology
open scoped Pointwise

/-- Entry test for an obstruction vector to be short. Precision in bits. -/
def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c

/-! ### Changing the sites and scale -/

/-! ### Main interface -/

/-! ### High-level API -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

/-- Soft max law for a function on tensors, expressed in exponential
coordinates (e.g., ρ = exp(price) if using nats). Scale 0 includes empty max = 0. -/
def SoftEq {J : Type} [Fintype J] (w y : ℝ) (x : J → ℝ) : Prop :=
  if 0 < w then y ^ w⁻¹ = ∑ j, x j ^ w⁻¹
  else ∀ b : ℝ, y ≤ b ↔ 0 ≤ b ∧ ∀ j, x j ≤ b

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistForm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable {K N I : Type}
  [Field K]

variable [Fintype N] [Finite I] (π : I → Perm N)

/-- The full permutation list. -/
abbrev full (N : Type) : Perm N → Perm N := id

variable {M : Type} [Fintype M]

/-- Permutations within blocks. -/
def blocks (N M : Type) : Perm N × Perm M → Perm (N ⊕ M) :=
  fun z => sumCongr z.1 z.2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Semiring
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor semiring

Encoding "up to mutual restriction" and the spectrum definition.
Tokens are tensors up to that relation.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

section Disjoint

/-! The literal direct sum on coordinate arrays:
alphabet at each site the tagged disjoint union of alphabets.
Data `block`: the special case with tags all j.
-/

variable {J : Type} (A : J → S → Type)

def embedBlock (j : J) (x : ∀ s, A j s) : ∀ s, Σ j, A j s :=
  fun s => ⟨j, x s⟩

def block (j : J) (t : (∀ s, A j s) → K) :
    (∀ s, Σ j, A j s) → K :=
  Function.extend (embedBlock A j) t 0

end Disjoint

open scoped NNReal

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Blocks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

variable {K S J X Y : Type}
  [Field K]

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_inj : Function.Injective (embedBlock A j) := by
  intro x y h
  funext s
  simpa [embedBlock] using congrFun h s

lemma block_embed (t : (∀ s, A j s) → K) (x) :
    block A j t (embedBlock A j x) = t x :=
  (embedBlock_inj A j).extend_apply ..

lemma block_zero (t : (∀ s, A j s) → K) (y) (hy : y ∉ Set.range (embedBlock A j)) :
    block A j t y = 0 := Function.extend_apply' _ _ _ hy

lemma block_site (t : (∀ s, A j s) → K) {x} (h : block A j t x ≠ 0) (s : S) :
    (x s).fst = j := by
  by_cases hx : x ∈ Set.range (embedBlock A j)
  · obtain ⟨_,rfl⟩ := hx
    rfl
  exact (h (block_zero A j t x hx)).elim

end Disjoint

/-! ## Multiplexing -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PeriodRelations_Score_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

/-! ### Rates -/

open Filter Topology

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_CAT_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonpositive curvature: paths

Basic CAT(0) API for thermal geometry. No completeness or properness in
`Space`. Uses squared-distance comparison with no chosen parametrization
data in the typeclass. The path `chord` is uniquely determined. Also polarization and
projection onto complete geodesically convex subsets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

/-- CAT(0) comparison: squared distance is strongly convex on chords. -/
class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

variable {a b z : X} {t : I}

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp <;> norm_num

/-- Closed under geodesic segments. -/
def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Duality
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩

lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩

lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero] <;> positivity⟩

lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)

end ShortEntry

/-! ### Alphabet combinatorics -/

/-! ### Product of tickets -/

/-! ### Exact-cost tickets -/

/-! ### Descending support on positive words -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

end IsPrice

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd

/-- Impose comparison `a ≤ b`. -/
def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose
variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)

/-- If a comparison follows from imposing in either direction, then it already holds,
assuming cancellation. -/
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  -- Expand the join power on the left; each piece uses one or the other comparison.
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

/-! ### Comparison -/

lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)

/-- Tropical comparison principle. -/
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-! ### Price extension -/

/-! ### Special cases of extension -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Menu
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

namespace Menu

lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

end Menu

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_TwistControlled
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controlled vector tensors and word types

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and select a type of tag word retaining nearly
the full price.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type}
  [Field K]

variable [Finite X]
  (v : I → X → K)

/-- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

variable [Finite I]

/-- Type fiber. -/
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}

open Filter

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Internal scales of a pulse

`Params q` matches "Parameters" (t:params). To keep circuit statements
small it contains just the powering exponent `k` (also the last stage)
and a single large parameter `B` in terms of which all geometric scales
are expressed; both depend on the digit position. The prime `q` is
fixed in asymptotics and not assumed prime here.

Geometry and exact pulse identities use just this finite setup.
When we build pulses for a whole family of digits we choose these
parameters and also use that `B` is sufficiently large.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Parameters and basic numerical hypotheses common to low and high pulses. -/
structure Params (q : ℕ) where
  /-- Target degree: the multiplicity at low positions and `q` at high positions. -/
  k : ℕ
  /-- Large parameter controlling walls, mesh size, errors. -/
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B

namespace Params

variable {q : ℕ} (p : Params q)

theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge

theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge

/-- Tolerance in horizontal fraction test. -/
def chi : ℝ := (p.B ^ 12)⁻¹

/-- Mirror slope cutoff T₀. -/
def T : ℝ := p.B ^ 120

/-- Slope cutoff for regular bins. -/
def U : ℝ := p.B ^ 130

/-- Slope gap. -/
def g : ℝ := (p.B ^ 200)⁻¹

/-- Upper bound on slope mesh. -/
def wf : ℝ := (p.B ^ 250)⁻¹

/-- Support bound outside sector W₀. -/
def W : ℝ := p.B ^ 5000

/-- Collar width and curvature. -/
def eta : ℝ := (p.B ^ 2)⁻¹

/-- Probe scale. -/
def c : ℝ := (p.B ^ 60)⁻¹

/-- Relative increase in probe scale. -/
def sigma : ℝ := (p.B ^ 45)⁻¹

/-- Depth precision in units of probe scale. -/
def zeta : ℝ := (p.B ^ 40)⁻¹

/-- Tangent window width. -/
def w0 : ℝ := (p.B ^ 15)⁻¹

/-- Tilt coefficient. -/
def kappa : ℝ := p.sigma / p.T

theorem T_pos : 0 < p.T := pow_pos p.B_pos _

theorem U_pos : 0 < p.U := pow_pos p.B_pos _

theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)

theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)

theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)

theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)

theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)

theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)

theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Bins
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

namespace Params

variable {q : ℕ} (p : Params q)

/-- Number of regular bins. Non-exposed to avoid expensive defeq checks
for types indexed by the bin count. -/
@[no_expose]
def count : ℕ := ⌈2 * p.U / p.wf⌉₊

theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ := by unfold count; rfl

/-- Regular bin width. -/
def mesh : ℝ := 2 * p.U / p.count

/-- Index of a pulse fan bin, parameterized by all pulse parameters. -/
def Bin := Fan.Bin p.count

instance instInhabitedBin : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))

instance instFintypeBin : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))

variable {p}

namespace Bin

variable (i : p.Bin)

/-- Regular bins are given by bounded slope intervals in [-U,U]. -/
def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False

end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-- Half-length of the controller baseline. -/
def extent : ℝ := p.B ^ 6000

/-! ### Elementary inclusions -/

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Vector with `n` lanes of signals on label set `E`. -/
abbrev Sig (n : ℕ) (E R : Type) := Fin n → E → R

variable {n : ℕ} {E R S : Type}

/-- Re-index the vector, at label `e`, by moving each lane index `j` to `π e j`. -/
def scramble (π : E → Equiv.Perm (Fin n)) (x : Sig n E R) : Sig n E R :=
  fun i e ↦ x ((π e).symm i) e

variable [CommRing R] [CommRing S]

/-- Pointwise homomorphism of vectors. -/
def sigMap (f : R →+* S) : Sig n E R →+* Sig n E S :=
  (f.compLeft E).compLeft (Fin n)

@[simp]
theorem sigMap_apply (f : R →+* S) (x : Sig n E R) (i : Fin n) (e : E) :
    sigMap f x i e = f (x i e) := rfl

variable (π : E → Equiv.Perm (Fin n))

variable (R) in
/-- The controller signal for incidence of output `i` and input `j`. -/
def permEntry (i j : Fin n) : E → R :=
  fun e ↦ if j = (π e).symm i then 1 else 0

variable (R)

theorem sum_permEntry (i : Fin n) :
    ∑ j, permEntry R π i j = 1 := by
  funext e
  simp [permEntry]

theorem permEntry_inv (i j : Fin n) :
    permEntry R π⁻¹ i j = permEntry R π j i := by
  funext e
  change (if j = π e i then (1 : R) else 0) = if i = (π e).symm j then 1 else 0
  simp only [Equiv.eq_symm_apply]
  simp only [eq_comm]

theorem permEntry_mul (i j l : Fin n) :
    permEntry R π i j * permEntry R π i l =
      if j = l then permEntry R π i j else 0 := by
  funext e
  rw [ite_apply]
  by_cases h : j = (π e).symm i
  · simp [permEntry, h, eq_comm]
  · simp [permEntry, h]

variable {R}
variable (φ : (E → R) →+* S)

theorem proj_row (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π i j) * ∑ l, φ (permEntry R π i l) * x l =
      φ (permEntry R π i j) * x j := by
  simp [Finset.mul_sum, ← mul_assoc, ← map_mul, permEntry_mul, apply_ite φ, ite_mul]

theorem proj_col (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l =
      φ (permEntry R π⁻¹ i j) * x i := by
  rw [permEntry_inv]
  exact proj_row π φ x j i

theorem rows_inv (x : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l = x i := by
  simp_rw [proj_col π φ x]
  rw [← Finset.sum_mul, ← map_sum, sum_permEntry, map_one, one_mul]

theorem rows_mul (x y : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π i j) * (x j * y j) =
      (∑ j, φ (permEntry R π i j) * x j) * ∑ j, φ (permEntry R π i j) * y j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm, proj_row, mul_right_comm, mul_assoc]

/-- Extension of the permutation action, still an automorphism, when
`φ` maps the genuine signals to some larger ring. -/
@[no_expose] def scrambleOver (φ : (E → R) →+* S) (π : E → Equiv.Perm (Fin n)) :
    (Fin n → S) ≃+* (Fin n → S) where
  toFun x i := ∑ j, φ (permEntry R π i j) * x j
  invFun x i := ∑ j, φ (permEntry R π⁻¹ i j) * x j
  left_inv x := funext (rows_inv π φ x)
  right_inv x := by
    funext i
    simpa only [inv_inv] using rows_inv π⁻¹ φ x i
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_mul' x y := funext (rows_mul π φ x y)

/-- Lead component of a paired pulse vector. -/
def lead : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.fst R R)

/-- Full component of a paired pulse vector. -/
def full : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.snd R R)

@[simp]
theorem lead_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    lead x i e = (x i e).1 := rfl

@[simp]
theorem full_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    full x i e = (x i e).2 := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Circuit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ}
  {p : Params q}
  {E : Type}
  {R : Type}

set_option maxRecDepth 4096 in
/-- All packets in a filtered product branch. -/
structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R

/-- Data in a multiplication stage (before gap split). -/
structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem count_pos : 0 < p.count := by
  rw [count_eq]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) p.U_pos) p.wf_pos)

theorem mesh_pos : 0 < p.mesh :=
  div_pos (mul_pos (by norm_num) p.U_pos) (Nat.cast_pos.mpr p.count_pos)

@[reducible] noncomputable def ec5220_1133_1_14 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec5220_1133_1_21 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec5220_1133_1_22 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec5220_1133_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def ec5220_1133_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec5220_1133_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec5220_1133_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def ec5220_1133_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec5220_1133_1_69 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec5220_1133_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec5220_1133_1_110 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec5220_1133_1_135 :
    Real :=
  ec5220_1133_1_22 ec5220_1133_1_50

@[reducible] noncomputable def ec5220_1133_1_301 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec5220_1133_1_397 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec5220_1133_1_399 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec5220_1133_1_516 :
    Real :=
  ec5220_1133_1_301 ec5220_1133_1_397 ec5220_1133_1_58

@[reducible] noncomputable def ec5220_1183_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec5220_1183_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec5220_1183_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec5220_1183_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec5220_1183_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec5220_1183_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec5220_1183_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec5220_1183_1_73 :
    Real :=
  ec5220_1183_1_33 ec5220_1183_1_40 ec5220_1183_1_12

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ}
  {E : Type}

/-! ### Split rules on vectors -/

abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K

abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K

/-- Unpack a packet. -/
def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l

def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l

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

open Build

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

@[reducible] noncomputable def ec9403_2955_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec9403_2955_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec9403_2955_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec9403_2955_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec9403_2955_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec9403_2955_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec9403_2955_1_30 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec9403_2955_1_31 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec9403_2955_1_46 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec9403_2955_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec9403_2955_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec9403_2955_1_110 :
    Real :=
  ec9403_2955_1_46 ec9403_2955_1_62 ec9403_2955_1_19

@[reducible] noncomputable def ec9403_4037_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec9403_4037_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def ec9403_4037_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec9403_4037_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec9403_4037_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec9403_4037_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec9403_4037_1_60 :
    Fintype (Fin ec9403_4037_1_45) :=
  Fin.fintype ec9403_4037_1_45

@[reducible] noncomputable def ec9403_4037_1_84 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec9403_4037_1_91 :
    Fin ec9403_4037_1_45 → Type :=
  fun (x : Fin ec9403_4037_1_45) ↦ Real

@[reducible] noncomputable def ec9403_4037_1_192 :
    ENNReal :=
  @OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)

@[reducible] noncomputable def ec9403_4037_1_195 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec9403_4037_1_266 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec9403_4037_1_268 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec9403_4037_1_361 :
    Real :=
  ec9403_4037_1_195 ec9403_4037_1_268 ec9403_4037_1_39

@[reducible] noncomputable def ec9403_5590_1_4 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec9403_5590_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec9403_5590_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec9403_5590_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec9403_5590_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec9403_5590_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec9403_5590_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec9403_5590_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec9403_5590_1_36 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec9403_5590_1_40 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec9403_5590_1_58 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec9403_5590_1_83 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec9403_5590_1_89 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec9403_5590_1_29)))

@[reducible] noncomputable def ec9403_5590_1_162 :
    Real :=
  ec9403_5590_1_58 ec9403_5590_1_89 ec9403_5590_1_28

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Mirror
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

@[reducible] noncomputable def ec14636_1774_1_5 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec14636_1774_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec14636_1774_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec14636_1774_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec14636_1774_1_20 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec14636_1774_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec14636_1774_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec14636_1774_1_72 :
    Real :=
  ec14636_1774_1_33 ec14636_1774_1_41 ec14636_1774_1_16

@[reducible] noncomputable def ec14636_1937_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec14636_1937_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec14636_1937_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec14636_1937_1_19 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec14636_1937_1_32 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec14636_1937_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec14636_1937_1_72 :
    Real :=
  ec14636_1937_1_32 ec14636_1937_1_40 ec14636_1937_1_16

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

open scoped Classical

variable {q : ℕ}
  (p : Params q)

/-! ### Gap separation -/

variable {P}

@[reducible] noncomputable def ec9761_2956_1_2 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec9761_2956_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec9761_2956_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec9761_2956_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec9761_2956_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec9761_2956_1_19 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec9761_2956_1_34 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec9761_2956_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec9761_2956_1_70 :
    Real :=
  ec9761_2956_1_34 ec9761_2956_1_42 ec9761_2956_1_14

@[reducible] noncomputable def ec9761_3869_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec9761_3869_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec9761_3869_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec9761_3869_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec9761_3869_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec9761_3869_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec9761_3869_1_30 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec9761_3869_1_46 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec9761_3869_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec9761_3869_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec9761_3869_1_17 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec9761_3869_1_64 :
    Real :=
  ec9761_3869_1_7 ec9761_3869_1_56

@[reducible] noncomputable def ec9761_3869_1_82 :
    Real :=
  ec9761_3869_1_46 ec9761_3869_1_53 ec9761_3869_1_18

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable {q : ℕ}
  (p : Params q)

@[reducible] noncomputable def ec52440_971_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec52440_971_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec52440_971_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec52440_971_1_20 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec52440_971_1_32 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec52440_971_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec52440_971_1_70 :
    Real :=
  ec52440_971_1_32 ec52440_971_1_40 ec52440_971_1_16

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Foundation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

/-- Initial label set (`Y`, permutation, `A`). -/
abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)

namespace Initial

variable {K : Type}
  [Field K]
  [NumberField K]
variable {q n : ℕ}

/-- The controller label. -/
def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

/-- Bound constant in low digits and raw seeds. -/
def exponent : ℕ := 200000

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

/-- A closed interval in [B⁻², q], used for normalized horizontal momentum. -/
structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q

namespace Window

variable {p : Params q}

def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)

@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]

variable (w : Window p)
  {h h' i : ℕ}

lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)

lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith

@[reducible] noncomputable def ec63037_3387_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec63037_3387_1_1 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec63037_3387_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 95807))

@[reducible] noncomputable def ec63037_3387_1_4 :
    DivisionRing Real :=
  @Field.toDivisionRing Real Real.instField

theorem ec63037_3387_1_6 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

@[reducible] noncomputable def ec63037_3387_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1272449))

@[reducible] noncomputable def ec63037_3387_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec63037_3387_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec63037_3387_1_13 :
    Nat → Real :=
  fun (i : Nat) ↦ ec63037_3387_1_8 i

@[reducible] noncomputable def ec63037_3387_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec63037_3387_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec63037_3387_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec63037_3387_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec63037_3387_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec63037_3387_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec63037_3387_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec63037_3387_1_30 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec63037_3387_1_34 :
    Real :=
  ec63037_3387_1_8 ec63037_3387_1_23

@[reducible] noncomputable def ec63037_3387_1_40 :
    Nat → Real :=
  fun (i : Nat) ↦ @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real Real.instRing))) i

@[reducible] noncomputable def ec63037_3387_1_45 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec63037_3387_1_47 :
    Nat → Real :=
  fun (i : Nat) ↦ ec63037_3387_1_0 (ec63037_3387_1_40 i)

@[reducible] noncomputable def ec63037_3387_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec63037_3387_1_24)))

theorem ec63037_3387_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec63037_3387_1_55 ec63037_3387_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec63037_3387_1_20) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec63037_3387_1_20) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec63037_3387_1_55 ec63037_3387_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec63037_3387_1_79 :
    Real :=
  ec63037_3387_1_45 ec63037_3387_1_55 ec63037_3387_1_20

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

@[reducible] noncomputable def ec75964_876_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67108863))

@[reducible] noncomputable def ec75964_876_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec75964_876_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 61))

@[reducible] noncomputable def ec75964_876_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec75964_876_1_18 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec75964_876_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1125899906842623))

@[reducible] noncomputable def ec75964_876_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9007199254740991))

@[reducible] noncomputable def ec75964_876_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 187))

@[reducible] noncomputable def ec75964_876_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec75964_876_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec75964_876_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec75964_876_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec75964_876_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec75964_876_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec75964_876_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec75964_876_1_76 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec75964_876_1_98 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec75964_876_1_114 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

theorem ec75964_876_1_164 :
    ∀ (b : Real), (@LE.le Real Real.instLE ec75964_876_1_114 b → False) → @LT.lt Real Real.instLT b ec75964_876_1_114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec75964_876_1_114

@[reducible] noncomputable def ec75964_876_1_444 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec75964_876_1_631 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec75964_876_1_642 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

theorem ec75964_876_1_805 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec75964_876_1_642 ec75964_876_1_76) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec75964_876_1_76) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec75964_876_1_76) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec75964_876_1_642 ec75964_876_1_76 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec75964_876_1_885 :
    Real :=
  ec75964_876_1_444 ec75964_876_1_642 ec75964_876_1_76

@[reducible] noncomputable def ec75964_910_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec75964_910_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec75964_910_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec75964_910_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec75964_910_1_14 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec75964_910_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec75964_910_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9007199254740991))

@[reducible] noncomputable def ec75964_910_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec75964_910_1_25 :
    Nat → Real :=
  fun (q : Nat) ↦ ec75964_910_1_15 q

@[reducible] noncomputable def ec75964_910_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec75964_910_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

theorem ec75964_910_1_53 :
    ∀ (b : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))

@[reducible] noncomputable def ec75964_910_1_178 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec75964_910_1_241 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec75964_910_1_244 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

theorem ec75964_910_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec75964_910_1_241 ec75964_910_1_40) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec75964_910_1_40) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec75964_910_1_40) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec75964_910_1_241 ec75964_910_1_40 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec75964_910_1_313 :
    Real :=
  ec75964_910_1_178 ec75964_910_1_241 ec75964_910_1_40

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent line interface

For Lemma t:transfer (depth transfer), the relevant curvature hypothesis on
the conditioning profile is the availability of supporting lines with
a quantitative gap outside a narrow window. We call such lines tangents.
Only finitely many are needed.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q : ℕ}

/-- A tangent to the conditioning profile; `t0` is the window center.
The line need not make exact contact at the center. -/
structure Tangent (p : Params q) (ψ : ℝ → ℝ) where
  A : ℝ
  C : ℝ
  t0 : ℝ
  t0_mem : t0 ∈ Set.Icc (1 + p.eta) (q - p.eta)
  A_mem : A ∈ Set.Icc 0 1
  C_nonpos : C ≤ 0
  support : ∀ t ∈ Set.Icc 1 (q : ℝ), A * t + C ≤ ψ t
  gap : ∀ t ∈ Set.Icc 1 (q : ℝ), p.w0 ≤ |t - t0| → A * t + C + p.zeta ≤ ψ t

/-- The profile is bounded by `q` on the band; the contact sets of finitely
many tangents cover its trimmed band. -/
def TangentCover (p : Params q) (ψ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 1 (q : ℝ), ψ t ≤ q) ∧
    ∃ S : Finset (Tangent p ψ),
      ∀ t ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta), ∃ l ∈ S, l.A * t + l.C = ψ t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap).
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

-- A fine sampling mesh; no need for explicit spacing.
theorem exists_samples : ∃ s : Finset ℝ,
    (∀ a ∈ s, a ∈ Set.Icc 1 (q : ℝ)) ∧
    (∀ t ∈ Set.Icc 1 (q : ℝ), ∃ a ∈ s, |t - a| < p.w0 / 2) := by
  obtain ⟨s, hs, hfin, hcov⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := (q : ℝ))).finite_cover_balls
      (half_pos p.w0_pos)
  refine ⟨hfin.toFinset, fun a ha => hs (hfin.mem_toFinset.mp ha), fun t ht => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov ht)
  exact ⟨a, hfin.mem_toFinset.mpr ha, (Real.dist_eq t a) ▸ Metric.mem_ball.mp hd⟩

def samples : Finset ℝ := p.exists_samples.choose

theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) :=
  p.exists_samples.choose_spec.1 a ha

theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := p.exists_samples.choose_spec.2 t ht

theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩

def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a

def intercept (a : ℝ) := -(p.eta * a ^ 2)

def line (a t : ℝ) := p.slopeAt a * t + p.intercept a

/-- Convex depth-conditioning profile (finite maximum of tangents). -/
def psi (t : ℝ) := p.samples.sup' p.samples_nonempty (fun a => p.line a t)

/-- Representation used to lift `psi` to PL functions. -/
theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) :=
  ⟨p.samples, p.samples_nonempty, p.slopeAt, p.intercept, fun _ => rfl⟩

theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t :=
  Finset.le_sup' (fun a => p.line a t) ha

theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t :=
  Finset.exists_mem_eq_sup' p.samples_nonempty (fun a => p.line a t)

theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]

theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h

theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)

theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a

theorem psi_convex : ConvexOn ℝ Set.univ p.psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨a, ha, eq⟩ := p.active (u * x + v * y)
  calc
    _ = _ := eq
    _ = u * p.line a x + v * p.line a y := by
      unfold line
      linear_combination -p.intercept a * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p.line_le ha _) hu)
      (mul_le_mul_of_nonneg_left (p.line_le ha _) hv)

theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Potential
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def ec62705_1028_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec62705_1028_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec62705_1028_1_14 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec62705_1028_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec62705_1028_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec62705_1028_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec62705_1028_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec62705_1028_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec62705_1028_1_221 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec62705_1028_1_283 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec62705_1028_1_40)))

@[reducible] noncomputable def ec62705_1028_1_284 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec62705_1028_1_292 :
    Real :=
  ec62705_1028_1_14 ec62705_1028_1_283

theorem ec62705_1028_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec62705_1028_1_284 ec62705_1028_1_27) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec62705_1028_1_27) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec62705_1028_1_27) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec62705_1028_1_284 ec62705_1028_1_27 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec62705_1028_1_355 :
    Real :=
  ec62705_1028_1_221 ec62705_1028_1_284 ec62705_1028_1_27

@[reducible] noncomputable def ec62705_1375_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec62705_1375_1_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec62705_1375_1_17 :
    Nat → Real :=
  fun (h : Nat) ↦ ec62705_1375_1_0 h

@[reducible] noncomputable def ec62705_1375_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec62705_1375_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec62705_1375_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec62705_1375_1_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec62705_1375_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec62705_1375_1_48 :
    Real :=
  ec62705_1375_1_0 ec62705_1375_1_20

@[reducible] noncomputable def ec62705_1375_1_64 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec62705_1375_1_75 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec62705_1375_1_25)))

@[reducible] noncomputable def ec62705_1375_1_79 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec62705_1375_1_26)))

@[reducible] noncomputable def ec62705_1375_1_91 :
    Real :=
  ec62705_1375_1_8 ec62705_1375_1_75

@[reducible] noncomputable def ec62705_1375_1_112 :
    Real :=
  ec62705_1375_1_64 ec62705_1375_1_79 ec62705_1375_1_20

@[reducible] noncomputable def ec62705_2045_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 106249))

@[reducible] noncomputable def ec62705_2045_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec62705_2045_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec62705_2045_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7935))

@[reducible] noncomputable def ec62705_2045_1_11 :
    Nat → Real :=
  fun (i : Nat) ↦ ec62705_2045_1_5 i

@[reducible] noncomputable def ec62705_2045_1_17 :
    Nat → Real :=
  fun (q : Nat) ↦ ec62705_2045_1_5 q

@[reducible] noncomputable def ec62705_2045_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec62705_2045_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec62705_2045_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

theorem ec62705_2045_1_38 :
    ∀ (b : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))

@[reducible] noncomputable def ec62705_2045_1_43 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec62705_2045_1_66 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec62705_2045_1_75 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec62705_2045_1_77 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

theorem ec62705_2045_1_94 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec62705_2045_1_77 (ec62705_2045_1_17 q)) (ec62705_2045_1_17 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec62705_2045_1_77 (ec62705_2045_1_17 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

theorem ec62705_2045_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec62705_2045_1_75 ec62705_2045_1_22) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec62705_2045_1_22) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec62705_2045_1_22) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec62705_2045_1_75 ec62705_2045_1_22 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec62705_2045_1_97 :
    Nat → Real :=
  fun (q : Nat) ↦ ec62705_2045_1_43 ec62705_2045_1_77 (ec62705_2045_1_17 q)

@[reducible] noncomputable def ec62705_2045_1_105 :
    Real :=
  ec62705_2045_1_66 ec62705_2045_1_75 ec62705_2045_1_22

@[reducible] noncomputable def ec62705_3523_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 643449))

@[reducible] noncomputable def ec62705_3523_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec62705_3523_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 48447))

@[reducible] noncomputable def ec62705_3523_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec62705_3523_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec62705_3523_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec62705_3523_1_21 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec62705_3523_1_32 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec62705_3523_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

theorem ec62705_3523_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec62705_3523_1_40 ec62705_3523_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec62705_3523_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec62705_3523_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec62705_3523_1_40 ec62705_3523_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec62705_3523_1_69 :
    Real :=
  ec62705_3523_1_32 ec62705_3523_1_40 ec62705_3523_1_14

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Budget
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q].
-/

section

/-- ψ with a cutoff at distance `a` from each endpoint. -/
def taper (a s : ℝ) : ℝ :=
  max (min (p.psi s) (p.B ^ 4 * min (s - (1 + a)) (q - a - s))) 0

variable {a s : ℝ}

@[reducible] noncomputable def ec87525_2831_1_1 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec87525_2831_1_7 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec87525_2831_1_10 :
    Nat → Real :=
  fun (q : Nat) ↦ @Nat.cast Real Real.instNatCast q

@[reducible] noncomputable def ec87525_2831_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec87525_2831_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec87525_2831_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec87525_2831_1_49 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec87525_2831_1_68 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec87525_2831_1_78 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec87525_2831_1_24)))

@[reducible] noncomputable def ec87525_2831_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec87525_2831_1_84 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec87525_2831_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec87525_2831_1_95 :
    Real :=
  ec87525_2831_1_1 ec87525_2831_1_78

@[reducible] noncomputable def ec87525_2831_1_106 :
    Nat → Real :=
  fun (q : Nat) ↦ ec87525_2831_1_49 ec87525_2831_1_84 (ec87525_2831_1_10 q)

@[reducible] noncomputable def ec87525_2831_1_113 :
    Real :=
  ec87525_2831_1_68 ec87525_2831_1_86 ec87525_2831_1_26

end

/-! ## The conditioning bill -/

/-! ## The shell, available depth and completion deficit -/

/-! ## Elementary facts -/

/-! ## Pointwise comparison -/

/-! ## Pieces for certifying the depth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Bank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace SeedBank

variable {K : Type}
  [Field K]
  [NumberField K]
  {n : ℕ}
  {E : Type}

/-- Wall height just after the filtered pulse. -/
abbrev rawZ (_m : ℕ) (M : ℝ) := M ^ 10

/-- Wall height after re-splitting. -/
abbrev splitZ (m : ℕ) (M : ℝ) := ((m : ℝ) * M) ^ 60

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l}
  {i j : ℕ}

@[reducible] noncomputable def ec95076_2748_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

theorem ec95076_2748_1_3 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

@[reducible] noncomputable def ec95076_2748_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 721))

@[reducible] noncomputable def ec95076_2748_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_2748_1_7 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec95076_2748_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_2748_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_2748_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_2748_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_2748_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_2748_1_43 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_2748_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_2748_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_2748_1_62 :
    Real :=
  ec95076_2748_1_5 ec95076_2748_1_54

theorem ec95076_2748_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_2748_1_51 ec95076_2748_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_2748_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_2748_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_2748_1_51 ec95076_2748_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec95076_2748_1_84 :
    Real :=
  ec95076_2748_1_43 ec95076_2748_1_51 ec95076_2748_1_16

@[reducible] noncomputable def ec95076_2965_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_2965_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec95076_2965_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_2965_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_2965_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_2965_1_44 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_2965_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_2965_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_2965_1_59 :
    Real :=
  ec95076_2965_1_7 ec95076_2965_1_52

@[reducible] noncomputable def ec95076_2965_1_82 :
    Real :=
  ec95076_2965_1_44 ec95076_2965_1_54 ec95076_2965_1_19

@[reducible] noncomputable def ec95076_3109_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_3109_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec95076_3109_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_3109_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_3109_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_3109_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_3109_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_3109_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_3109_1_83 :
    Real :=
  ec95076_3109_1_42 ec95076_3109_1_52 ec95076_3109_1_18

@[reducible] noncomputable def ec95076_3317_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 831))

@[reducible] noncomputable def ec95076_3317_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec95076_3317_1_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_3317_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_3317_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10985))

@[reducible] noncomputable def ec95076_3317_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec95076_3317_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_3317_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_3317_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_3317_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_3317_1_49 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_3317_1_74 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_3317_1_76 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_3317_1_86 :
    Real :=
  ec95076_3317_1_8 ec95076_3317_1_76

theorem ec95076_3317_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_3317_1_74 ec95076_3317_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_3317_1_19) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_3317_1_19) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_3317_1_74 ec95076_3317_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec95076_3317_1_124 :
    Real :=
  ec95076_3317_1_49 ec95076_3317_1_74 ec95076_3317_1_19

theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)

@[reducible] noncomputable def ec95076_4471_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec95076_4471_1_10 :
    Nat → Real :=
  fun (q : Nat) ↦ ec95076_4471_1_7 q

@[reducible] noncomputable def ec95076_4471_1_12 :
    Nat → Real :=
  fun (i : Nat) ↦ ec95076_4471_1_7 i

@[reducible] noncomputable def ec95076_4471_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_4471_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_4471_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_4471_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_4471_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_4471_1_62 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_4471_1_68 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_4471_1_69 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec95076_4471_1_72 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec95076_4471_1_22 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_4471_1_86 :
    Nat → Real :=
  fun (q : Nat) ↦ ec95076_4471_1_39 ec95076_4471_1_69 (ec95076_4471_1_10 q)

@[reducible] noncomputable def ec95076_4471_1_98 :
    Real :=
  ec95076_4471_1_62 ec95076_4471_1_68 ec95076_4471_1_18

@[reducible] noncomputable def ec95076_5935_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15957))

@[reducible] noncomputable def ec95076_5935_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1215))

@[reducible] noncomputable def ec95076_5935_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1919))

@[reducible] noncomputable def ec95076_5935_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 321120920835135874531327))

@[reducible] noncomputable def ec95076_5935_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20551738933448695970004991))

@[reducible] noncomputable def ec95076_5935_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629174706175))

@[reducible] noncomputable def ec95076_5935_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 271743856890250864176922623))

@[reducible] noncomputable def ec95076_5935_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec95076_5935_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 604462909807314587353087))

@[reducible] noncomputable def ec95076_5935_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10275869466724347985002495))

@[reducible] noncomputable def ec95076_5935_1_23 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_5935_1_24 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec95076_5935_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec95076_5935_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9223372036854775807))

@[reducible] noncomputable def ec95076_5935_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec95076_5935_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26093))

@[reducible] noncomputable def ec95076_5935_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec95076_5935_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 252401043776416797381623806))

@[reducible] noncomputable def ec95076_5935_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_5935_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec95076_5935_1_49 :
    Nat → Real :=
  fun (i : Nat) ↦ ec95076_5935_1_24 i

@[reducible] noncomputable def ec95076_5935_1_50 :
    Nat → Real :=
  fun (q : Nat) ↦ ec95076_5935_1_24 q

@[reducible] noncomputable def ec95076_5935_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_5935_1_71 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_5935_1_73 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_5935_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec95076_5935_1_79 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec95076_5935_1_80 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

theorem ec95076_5935_1_88 :
    ∀ (b : Nat), @LE.le Nat instLENat ec95076_5935_1_58 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec95076_5935_1_58) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec95076_5935_1_58

@[reducible] noncomputable def ec95076_5935_1_96 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_5935_1_107 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_5935_1_125 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec95076_5935_1_142 :
    Real :=
  ec95076_5935_1_24 ec95076_5935_1_80

theorem ec95076_5935_1_148 :
    ∀ (i : Nat), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec95076_5935_1_80) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec95076_5935_1_80 i hi

@[reducible] noncomputable def ec95076_5935_1_265 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ ec95076_5935_1_107 (ec95076_5935_1_49 i)

@[reducible] noncomputable def ec95076_5935_1_276 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_5935_1_327 :
    Nat → Nat → Real :=
  fun (q i : Nat) ↦ ec95076_5935_1_265 i (ec95076_5935_1_50 q)

@[reducible] noncomputable def ec95076_5935_1_357 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec95076_5935_1_359 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec95076_5935_1_80 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_5935_1_361 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

theorem ec95076_5935_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_5935_1_361 ec95076_5935_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_5935_1_71) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_5935_1_71) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_5935_1_361 ec95076_5935_1_71 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec95076_5935_1_464 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec95076_5935_1_357 (ec95076_5935_1_50 q)) (ec95076_5935_1_50 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec95076_5935_1_357 (ec95076_5935_1_50 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

@[reducible] noncomputable def ec95076_5935_1_479 :
    Nat → Real :=
  fun (q : Nat) ↦ ec95076_5935_1_107 ec95076_5935_1_357 (ec95076_5935_1_50 q)

@[reducible] noncomputable def ec95076_5935_1_523 :
    Real :=
  ec95076_5935_1_276 ec95076_5935_1_361 ec95076_5935_1_71

@[reducible] noncomputable def ec95076_6915_1_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_6915_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec95076_6915_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec95076_6915_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec95076_6915_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_6915_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

theorem ec95076_6915_1_30 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec95076_6915_1_24 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec95076_6915_1_24 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_6915_1_24

@[reducible] noncomputable def ec95076_6915_1_91 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_6915_1_122 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_6915_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_6915_1_157 :
    Real :=
  ec95076_6915_1_91 ec95076_6915_1_124 ec95076_6915_1_21

@[reducible] noncomputable def ec95076_7715_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec95076_7715_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 330559))

@[reducible] noncomputable def ec95076_7715_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5119))

@[reducible] noncomputable def ec95076_7715_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec95076_7715_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4390121))

@[reducible] noncomputable def ec95076_7715_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec95076_7715_1_20 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_7715_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_7715_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec95076_7715_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67997))

@[reducible] noncomputable def ec95076_7715_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec95076_7715_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_7715_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec95076_7715_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_7715_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec95076_7715_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_7715_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec95076_7715_1_66 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_7715_1_77 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_7715_1_83 :
    (x : Nat) → [self : OfNat (Fin ec95076_7715_1_45) x] → Fin ec95076_7715_1_45 :=
  @OfNat.ofNat (Fin ec95076_7715_1_45)

@[reducible] noncomputable def ec95076_7715_1_89 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec95076_7715_1_218 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_7715_1_221 :
    {i : Nat} → OfNat (Fin ec95076_7715_1_45) i :=
  @Fin.instOfNat ec95076_7715_1_45 (@Nat.instNeZeroSucc ec95076_7715_1_55)

@[reducible] noncomputable def ec95076_7715_1_327 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

theorem ec95076_7715_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_7715_1_327 ec95076_7715_1_37) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_7715_1_37) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_7715_1_37) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_7715_1_327 ec95076_7715_1_37 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec95076_7715_1_460 :
    Real :=
  ec95076_7715_1_218 ec95076_7715_1_327 ec95076_7715_1_37

@[reducible] noncomputable def ec95076_8674_1_1 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_8674_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def ec95076_8674_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec95076_8674_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_8674_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_8674_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_8674_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec95076_8674_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec95076_8674_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def ec95076_8674_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_8674_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec95076_8674_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_8674_1_28 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_8674_1_33 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec95076_8674_1_41 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_8674_1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

theorem ec95076_8674_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_8674_1_48 ec95076_8674_1_13) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_8674_1_13) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_8674_1_13) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_8674_1_48 ec95076_8674_1_13 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec95076_8674_1_77 :
    Real :=
  ec95076_8674_1_41 ec95076_8674_1_48 ec95076_8674_1_13

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_9675_1_1 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_9675_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_9675_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec95076_9675_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec95076_9675_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_9675_1_151 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_9675_1_200 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_9675_1_203 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_9675_1_261 :
    Real :=
  ec95076_9675_1_151 ec95076_9675_1_203 ec95076_9675_1_20

@[reducible] noncomputable def ec95076_10076_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_10076_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec95076_10076_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_10076_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec95076_10076_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_10076_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_10076_1_77 :
    (x : Nat) → [self : OfNat (Fin ec95076_10076_1_39) x] → Fin ec95076_10076_1_39 :=
  @OfNat.ofNat (Fin ec95076_10076_1_39)

@[reducible] noncomputable def ec95076_10076_1_78 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec95076_10076_1_83 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_10076_1_207 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_10076_1_211 :
    {i : Nat} → OfNat (Fin ec95076_10076_1_39) i :=
  @Fin.instOfNat ec95076_10076_1_39 (@Nat.instNeZeroSucc ec95076_10076_1_52)

@[reducible] noncomputable def ec95076_10076_1_288 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_10076_1_291 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec95076_10076_1_52 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_10076_1_393 :
    Real :=
  ec95076_10076_1_207 ec95076_10076_1_288 ec95076_10076_1_35

@[reducible] noncomputable def ec95076_10212_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_10212_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_10212_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec95076_10212_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_10212_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec95076_10212_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec95076_10212_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_10212_1_30 :
    (x : Nat) → [self : OfNat (Fin ec95076_10212_1_13) x] → Fin ec95076_10212_1_13 :=
  @OfNat.ofNat (Fin ec95076_10212_1_13)

@[reducible] noncomputable def ec95076_10212_1_49 :
    {i : Nat} → OfNat (Fin ec95076_10212_1_13) i :=
  @Fin.instOfNat ec95076_10212_1_13 (@Nat.instNeZeroSucc ec95076_10212_1_14)

@[reducible] noncomputable def ec95076_10212_1_50 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_10212_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_10212_1_91 :
    Real :=
  ec95076_10212_1_50 ec95076_10212_1_62 ec95076_10212_1_20

@[reducible] noncomputable def ec95076_10372_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_10372_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_10372_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000))

@[reducible] noncomputable def ec95076_10372_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_10372_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_10372_1_29 :
    (x : Nat) → [self : OfNat (Fin ec95076_10372_1_12) x] → Fin ec95076_10372_1_12 :=
  @OfNat.ofNat (Fin ec95076_10372_1_12)

@[reducible] noncomputable def ec95076_10372_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_10372_1_45 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_10372_1_46 :
    {i : Nat} → OfNat (Fin ec95076_10372_1_12) i :=
  @Fin.instOfNat ec95076_10372_1_12 (@Nat.instNeZeroSucc ec95076_10372_1_13)

@[reducible] noncomputable def ec95076_10372_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec95076_10372_1_13 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_10372_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_10372_1_82 :
    Real :=
  ec95076_10372_1_45 ec95076_10372_1_56 ec95076_10372_1_18

@[reducible] noncomputable def ec95076_11837_1_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_11837_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec95076_11837_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec95076_11837_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_11837_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_11837_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_11837_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_11837_1_47 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_11837_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec95076_11837_1_18)))

@[reducible] noncomputable def ec95076_11837_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_11837_1_59 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec95076_11837_1_18 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_11837_1_69 :
    Real :=
  ec95076_11837_1_8 ec95076_11837_1_59

@[reducible] noncomputable def ec95076_11837_1_85 :
    Real :=
  ec95076_11837_1_47 ec95076_11837_1_55 ec95076_11837_1_22

@[reducible] noncomputable def ec95076_11931_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec95076_11931_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec95076_11931_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_11931_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec95076_11931_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_11931_1_28 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec95076_11931_1_44 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_11931_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec95076_11931_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_11931_1_62 :
    Real :=
  ec95076_11931_1_7 ec95076_11931_1_52

@[reducible] noncomputable def ec95076_11931_1_85 :
    Real :=
  ec95076_11931_1_44 ec95076_11931_1_55 ec95076_11931_1_20

@[reducible] noncomputable def ec95076_12065_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec95076_12065_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec95076_12065_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec95076_12065_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec95076_12065_1_85 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec95076_12065_1_254 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec95076_12065_1_350 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec95076_12065_1_465 :
    Real :=
  ec95076_12065_1_254 ec95076_12065_1_350 ec95076_12065_1_45

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l}
  {i j : ℕ}

@[reducible] noncomputable def ec64359_1088_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec64359_1088_1_11 :
    Nat → Real :=
  fun (i : Nat) ↦ ec64359_1088_1_7 i

@[reducible] noncomputable def ec64359_1088_1_12 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec64359_1088_1_14 :
    Nat → Real :=
  fun (q : Nat) ↦ ec64359_1088_1_7 q

@[reducible] noncomputable def ec64359_1088_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec64359_1088_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_1088_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_1088_1_59 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_1088_1_71 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec64359_1088_1_73 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec64359_1088_1_74 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec64359_1088_1_88 :
    Nat → Nat → Real :=
  fun (q i : Nat) ↦ @ec64359_1088_1_12 (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) (ec64359_1088_1_14 q) (ec64359_1088_1_11 i)

@[reducible] noncomputable def ec64359_1088_1_89 :
    Nat → Real :=
  fun (q : Nat) ↦ @ec64359_1088_1_12 (@instHMul Real Real.instMul) ec64359_1088_1_71 (ec64359_1088_1_14 q)

@[reducible] noncomputable def ec64359_1088_1_102 :
    Real :=
  ec64359_1088_1_59 ec64359_1088_1_74 ec64359_1088_1_18

@[reducible] noncomputable def ec64359_1344_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec64359_1344_1_12 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec64359_1344_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_1344_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec64359_1344_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def ec64359_1344_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_1344_1_27 :
    Real :=
  @ec64359_1344_1_2 (@ec64359_1344_1_12 (by infer_instance))

@[reducible] noncomputable def ec64359_1344_1_35 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_1344_1_44 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec64359_1344_1_73 :
    Real :=
  ec64359_1344_1_35 ec64359_1344_1_44 ec64359_1344_1_15

@[reducible] noncomputable def ec64359_2062_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec64359_2062_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec64359_2062_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec64359_2062_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_2062_1_20 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_2062_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_2062_1_43 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec64359_2062_1_44 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec64359_2062_1_74 :
    Real :=
  ec64359_2062_1_33 ec64359_2062_1_44 ec64359_2062_1_17

@[reducible] noncomputable def ec64359_2281_1_3 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec64359_2281_1_9 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec64359_2281_1_17 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec64359_2281_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec64359_2281_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))

@[reducible] noncomputable def ec64359_2281_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_2281_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec64359_2281_1_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_2281_1_43 :
    Real :=
  @ec64359_2281_1_3 (@ec64359_2281_1_17 (by infer_instance))

@[reducible] noncomputable def ec64359_2281_1_52 :
    Real :=
  ec64359_2281_1_9 ec64359_2281_1_43

@[reducible] noncomputable def ec64359_2281_1_56 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_2281_1_81 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec64359_2281_1_20)))

@[reducible] noncomputable def ec64359_2281_1_151 :
    Real :=
  ec64359_2281_1_56 ec64359_2281_1_81 ec64359_2281_1_25

@[reducible] noncomputable def ec64359_3263_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def ec64359_3263_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_3263_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec64359_3263_1_19 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_3263_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_3263_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec64359_3263_1_72 :
    Real :=
  ec64359_3263_1_33 ec64359_3263_1_40 ec64359_3263_1_14

@[reducible] noncomputable def ec64359_4088_1_18 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec64359_4088_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec64359_4088_1_54 :
    Nat → Real :=
  fun (q : Nat) ↦ ec64359_4088_1_19 q

@[reducible] noncomputable def ec64359_4088_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec64359_4088_1_63 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec64359_4088_1_78 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def ec64359_4088_1_79 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec64359_4088_1_86 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec64359_4088_1_87 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec64359_4088_1_109 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec64359_4088_1_120 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec64359_4088_1_132 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec64359_4088_1_140 :
    (x : Nat) → [self : OfNat (Fin ec64359_4088_1_63) x] → Fin ec64359_4088_1_63 :=
  @OfNat.ofNat (Fin ec64359_4088_1_63)

@[reducible] noncomputable def ec64359_4088_1_190 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec64359_4088_1_278 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec64359_4088_1_281 :
    {i : Nat} → OfNat (Fin ec64359_4088_1_63) i :=
  @Fin.instOfNat ec64359_4088_1_63 (@Nat.instNeZeroSucc ec64359_4088_1_86)

@[reducible] noncomputable def ec64359_4088_1_384 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec64359_4088_1_390 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec64359_4088_1_391 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec64359_4088_1_86 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec64359_4088_1_501 :
    Nat → Real :=
  fun (q : Nat) ↦ ec64359_4088_1_120 ec64359_4088_1_390 (ec64359_4088_1_54 q)

@[reducible] noncomputable def ec64359_4088_1_549 :
    Real :=
  ec64359_4088_1_278 ec64359_4088_1_384 ec64359_4088_1_87

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ}
  {p : Params q}
  {l : Tangent p p.psi}
  {E : Type}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ}
  {b c w : p.Bin}

@[reducible] noncomputable def ec2407_2229_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec2407_2229_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec2407_2229_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec2407_2229_1_19 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec2407_2229_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec2407_2229_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec2407_2229_1_69 :
    Real :=
  ec2407_2229_1_33 ec2407_2229_1_41 ec2407_2229_1_16

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Copy_Mask
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S X I : Type} [Field K]

/-! ## The test -/

variable {A B J : Type}
abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)

variable [Fintype A] [Fintype B]

section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))

def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

end Fermion

end

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

end Fermion

end

end

section -- Fermion/Pascal

/-! # Pascal minors in the integral fermion pairing -/

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

end Fermion

end

section -- Fermion/WickModes

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace Fermion

open Finset
open scoped BigOperators

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-- Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-- The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

end Fermion

end

section -- Fermion/FermionCutoff

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

section -- Fermion/WickPolynomial

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-- The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

end Fermion

end

end

section -- Fermion/FermionBalanced

/-! # Energy conservation in the truncated crossing identity -/

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

open Finset Real

noncomputable section

/-- Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

/-- Logarithm of the partition function written as a sum over modes. -/
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))

end

end

section -- EnergyPartition

/-! # The free-energy limit of the fermionic partition function

The midpoint sum on modes of energy `i + 1/2` lies between the left and right sums
for a decreasing integrable profile. Their difference is its first summand.
-/

noncomputable section

section

open MeasureTheory Real Set Filter Topology

/-- Free energy contributed by a single mode at scaled energy `x`. -/
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))

/-- The coefficient of the reciprocal inverse temperature in the log partition function. -/
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x

end

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Wick
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickFields

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)

end Fermion

end

section -- Fermion/WickOrder

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

end Fermion

end

section -- Fermion/WickReversal

/-! # Interchanging the two blocks of a Wick matching -/

namespace Fermion.Matching

variable {α : Type*}

/-- Keep a new first field of the right block unpaired. -/
def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩

/-- Insert a pair joining the row at position `j` to a new right-hand field `x`. -/
def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩

/-- The empty matching against a block of length zero. -/
def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)

/-- The same edges, with the left and right blocks exchanged. -/
def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)

end Fermion.Matching

end

section -- Fermion/WickResidual

/-! # Ordered unmatched fields under exchange of the two Wick blocks -/

namespace Fermion.Matching

variable {α : Type*}

/-- The fields of the left word that survive the contractions, in their original order. -/
def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p

/-- The fields of the right word that survive the contractions, in their original order. -/
def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p

end Fermion.Matching

end

section -- Fermion/WickReversalSign

/-! # Signs of Wick contractions under exchange of the blocks -/

namespace Fermion.Matching

variable {α k : Type*} [CommRing k]

/-- The number of contracted pairs. -/
def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1

@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]

@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]

@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]

@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]

@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]

end Fermion.Matching

end

section -- Fermion/WickReversalEquiv

/-! # Reversing a partial Wick matching twice -/

namespace Fermion.Matching

variable {α : Type*}

@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]; rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl

@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl

@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]; rfl
    · simp only [reverse, reverse_pairAt, ih]; rfl

/-- Interchanging blocks induces a bijection on all partial Wick matchings. -/
def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l

end Fermion.Matching

end

section -- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

end Fermion

end

section -- Fermion/WickContraction

/-! # Scalar contractions between finite fermionic fields -/

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end

section -- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickKernel

/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)

/-- On coefficient sequences this is multiplication by `1-X`. -/
def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)

end Fermion

end

end

section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

/-- A single kernel retaining precisely the first `n` nonnegative coefficients
in its chosen expansion variable. -/
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t

end Fermion

end

end

section -- Fermion/WickPoles

/-! # Pole orders of partial Wick contractions

A matched pair of derivative orders `i,j` contributes `i+j+1` poles.
Each unmatched field has strictly positive doubled energy, so a partial
matching of equal-size lists loses at least one pole.
-/

namespace Fermion

variable {α : Type*}

/-- Doubled energy of a list of possibly labeled differentiated fields. -/
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum

theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega

namespace Matching

/-- Total Laurent pole order for the pairs in a Wick matching. -/
def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p

end Matching
end Fermion

end

section -- Fermion/WickClear

/-! # Clearing contraction kernels in a Laurent matrix entry

At a fixed degree, a Laurent polynomial residual uses finitely many
coefficients of the propagator. Clearing a pole of order `L` takes `L`
backward differences before this finite convolution.
-/

noncomputable section
namespace Fermion
open Filter LaurentPolynomial

/-- The coefficient action of a Laurent polynomial on a two-sided sequence. -/
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Extraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickNormalMatrix

/-! # Stabilization of normal products on finite Fock spaces -/

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

end Fermion

end

end

section -- Fermion/WickDeterminant

/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

end Fermion

end

section -- Fermion/FermionLaurent

/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Crossing for tensor prices

Generalize the complex crossing decomposition in `Tensor.WireGeometry` to an arbitrary field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

abbrev W (X : Type) := wire X K
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

variable {K}
def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! ## A charge calculus (compare TP) -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_FullWidth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

variable {K S X I J : Type} [Field K]

namespace Full

open Filter

lemma remove_linear {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1) * b^n) : a ≤ b := by
  by_contra! ba
  have ha := hb.trans_lt ba
  have h₁ := div_nonneg hb ha.le
  have h₂ := (div_lt_one ha).mpr ba
  obtain ⟨n, hn⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1))).exists
  rw [pow_one, ← add_one_mul, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha n)] at hn
  exact hn.not_ge (h n)

end Full


end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_LogApprox
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log approximation

Apply Stone–Weierstrass to the algebra spanned by evaluations of spectral points.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace LogApprox

variable {K S : Type}
  [Field K]
  {A : Type*}

lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp <;> linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]

end LogApprox


end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Width
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalized Gaussian mean width

Small definition module. Generalizes the existing `OAI.NumberTheory.Transcendence.Tensor.Flat.width`;
cf. also the existing `SpectralBooks.meanWidth` on nonempty configurations in
`OAI/LinearAlgebra/SpectralBooks/Width.lean`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width, normalized to return the length on a segment.
Returns zero also on the empty set. -/
noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_MeanWidth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width on arbitrary finite sets

Extend the spectral mean width to the empty set by zero.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open MeasureTheory ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Placement
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

/-- Edges (a j,b j) meet every cut separating two vertices of f. -/
def Spans (f : I → S) (a b : J → S) : Prop :=
  ∀ c : Set S, (∀ j, a j ∈ c ↔ b j ∈ c) → ∀ i i', (f i ∈ c ↔ f i' ∈ c)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Powers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unbounded precision receipts

Away from number fields, the transaction argument gives
ordinary asymptotic comparison; indeed can descend this through
any field extension.

We keep the unbounded precision all the way through
TensorPrice/Mask's descent argument. Adapted from that file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

namespace PowerComparison

-- Also compare duality argument in Tensor/Dual/Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

end PowerComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_PriceImage
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending ordinary points by compact price slices

The two-object separation criterion for the compact slice of prices
of width one.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F E S : Type} [Field K] [Field F] [Field E]

lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable

/-- An infinite field which is not a number field. -/
lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Wiring
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Explicit wiring

Spell out the restrictions via equating labels, not just existence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

/-- In a component meeting f. -/
def Wiring.Linked (f : I → S) (a b : J → S) (s : S) : Prop :=
  ∀ c : Set S, (∀ i, f i ∈ c) → (∀ j, a j ∈ c ↔ b j ∈ c) → s ∈ c

/-- Equate incident labels. For disconnected graphs set unused
components to a fixed symbol. -/
def Wiring.Vertex (f : I → S) (a b : J → S) (d : X)
    (p : (J → X × X) × (I → X)) (s : S) : Prop :=
  ∃ x : X, (¬ Wiring.Linked f a b s → x = d) ∧
    (∀ i, f i = s → p.2 i = x) ∧
    (∀ j, a j = s → (p.1 j).1 = x) ∧
    (∀ j, b j = s → (p.1 j).2 = x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Zeta_PrincipalDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open IsDedekindDomain NumberField

/-- There are principal primes of absolute local degree one over arbitrarily large
rational primes, in any number field. (In the Galois case these rational primes
split completely.) This supplies the digit prime in the regular data in
Chapter 2. -/
def HasPrincipalPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.IsPrincipal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.Prime v.asIdeal.absNorm ∧ n < v.asIdeal.absNorm

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Zeta_Symmetry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Strip zero reflection symmetry (consequence of the functional equation). -/
def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0

/-- Continuation and reflection input for the critical-line theorem. -/
def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

section Inclusion

variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}

/-- Normed algebra structure from inclusion. -/
abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }

end Inclusion

/-! ### The valuation ring and its topology -/

/-! ### Algebras on valuation rings -/

/-! ### The p-adic integers -/

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

/-- The possible denominators. -/
@[expose] def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ray
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

namespace RProd

open RestrictedProduct

variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}

def pi (U : (i : ι) → Set (X i)) : Set (Πʳ i, [X i, A i]) := {x | ∀ i, x i ∈ U i}

variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}

lemma exists_pi (ha : ∀ i, IsOpen (A i)) {s : Set (Πʳ i, [X i, A i])} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ i, U i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, U i = A i) ∧ pi U ⊆ s := by
  let S := {i | x i ∈ A i}
  let x' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨x, fun _ hi => hi⟩
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  have h' : inclusion X A h ⁻¹' s ∈ 𝓝 x' := (continuous_inclusion h).tendsto x' hs
  rw [isEmbedding_coe_of_principal.isInducing.nhds_eq_comap, nhds_pi, mem_comap] at h'
  obtain ⟨t, ht, hts⟩ := h'
  obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.mp ht
  let U i := {y | (i ∈ S → y ∈ A i) ∧ (i ∈ I → y ∈ u i)}
  refine ⟨U, fun i => ?_, ?_, fun y hy => ?_⟩
  · dsimp only [U]
    refine inter_mem ?_ (mem_of_superset (hu i) (fun _ h' _ => h'))
    by_cases hi : i ∈ S
    · exact mem_of_superset ((ha i).mem_nhds hi) (fun _ ha' _ => ha')
    exact mem_of_superset univ_mem (fun _ _ hi' => (hi hi').elim)
  · have : Iᶜ ∈ cofinite := by simpa
    filter_upwards [le_principal_iff.mp h, this] with i hi hi'
    ext
    simp [U, hi, show i ∉ I from hi']
  · let y' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨y, fun i hi => (hy i).1 hi⟩
    exact @hts y' (hut fun i => (hy i).2)

end RProd

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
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

lemma ideal_ext {I J : (FracIdeal K)ˣ} (h : ∀ v, count K v I.val = count K v J.val) :
    I = J := by
  apply Units.ext
  exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm.trans
    (by simp_rw [h]; exact finprod_heightOneSpectrum_factorization' K J.ne_zero)

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_AnalyticDedekind
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dedekind zeta and ideals

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Filter
open scoped Topology

namespace Artin.Dedekind

variable (K : Type) [Field K] [NumberField K]

def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)

abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

open scoped Classical

end Artin.Dedekind

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_FilterAverage
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Averaging along a filter

Given a proper filter, construct "averaging" linear maps on all families
of vectors (finite-dimensional target space), commuting with all linear
maps and picking out the eventual value on eventually constant families.
This is algebraic only. Useful to solve systems of linear equations for
vectors in possibly infinitely many different finite-dimensional spaces:
if for each finite set of constraints we have some solution on those,
averaging over the finite sets gives a simultaneous solution.
-/

open Filter

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {ι : Type*} (F : Filter ι) [NeBot F] (K : Type*) [Field K]

theorem exists_scalarAverage :
    ∃ A : (ι → K) →ₗ[K] K, ∀ (f : ι → K) (c : K), (∀ᶠ i in F, f i = c) → A f = c := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Germ F K))
  let π : (ι → K) →ₗ[K] Germ F K := ⟨⟨fun f => ↑f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨L.comp π, fun f c h => ?_⟩
  have : π f = c • 1 := by
    exact Germ.coe_eq (g := fun _ => c • 1) |>.mpr <| by simpa [EventuallyEq] using h
  rw [LinearMap.comp_apply, this, map_smul, hL, smul_eq_mul, mul_one]

def scalarAverage := (exists_scalarAverage F K).choose

variable {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

theorem exists_average (f : ι → V) :
    ∃ v, ∀ φ : V →ₗ[K] K, φ v = scalarAverage F K (fun i => φ (f i)) := by
  let test : Module.Dual K V →ₗ[K] (ι → K) :=
    ⟨⟨fun φ i => φ (f i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨(Module.evalEquiv K V).symm ((scalarAverage F K).comp test),
    fun φ => Module.apply_evalEquiv_symm_apply ..⟩

theorem dual_ext {v w : V} (h : ∀ φ : V →ₗ[K] K, φ v = φ w) : v = w :=
  (Module.evalEquiv K V).injective <| LinearMap.ext h

section

/-- Algebraic averaging along a proper filter, natural in finite-dimensional vector spaces.
For an improper filter, any family would have every possible eventual value; we do not
define that case. -/
def filterAverage : (ι → V) →ₗ[K] V where
  toFun f := (exists_average F K f).choose
  map_add' f g := by
    apply dual_ext K
    intro φ
    rw [map_add, (exists_average ..).choose_spec, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_add]
    exact congrArg _ (funext fun i => map_add φ (f i) (g i))
  map_smul' c f := by
    apply dual_ext K
    intro φ
    rw [RingHom.id_apply, map_smul, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_smul]
    exact congrArg _ (funext fun i => map_smul φ c (f i))

theorem filterAverage_eq {f : ι → V} {v : V} (h : ∀ᶠ i in F, f i = v) :
    filterAverage F K f = v :=
  dual_ext K fun φ =>
    ((exists_average F K f).choose_spec φ).trans
      ((exists_scalarAverage F K).choose_spec _ _ (h.mono fun _ => congrArg φ))

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Pairing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character pairing of Artin representations

We extend normalized summation to the infinite compact-group setting;
the extension only needs to be meaningful on characters of these
representations. The pairing has its finite-group formula in terms of
the averaging functional; in particular it is bilinear in characters.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type}
  [Field k]
  [Group G]
  [TopologicalSpace G]

variable [CharZero k]

variable [IsTopologicalGroup G]

variable [CompactSpace G]


open Filter

/-- Sample average over coset representatives. -/
def sampleMean (U : OpenNormalSubgroup G) : (G → k) →ₗ[k] k :=
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  (Nat.card (G ⧸ U.toSubgroup) : k)⁻¹ •
    ∑ t : G ⧸ U.toSubgroup, LinearMap.proj (t.out : G)


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_Coind
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction of Artin representations; Frobenius reciprocity

We use the usual coinduction model. Besides the usual right adjunction,
in our open finite-index situation with injective group map
we also give the left adjunction, using the natural extension-by-zero
inside the function model. In particular our inductions include
from open subgroups.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type}
  [Field k]
  [Group G]
  [TopologicalSpace G]
  [Group H]
  [TopologicalSpace H]
  [IsTopologicalGroup H]
  [CompactSpace H]
  (f : G →* H)
  (ho : IsOpenMap f)
  (hc : Continuous f)
  (hi : Function.Injective f)

theorem finite_quotient_range (ho : IsOpenMap f) : Finite (H ⧸ f.range) :=
  f.range.quotient_finite_of_isOpen ho.isOpen_range


section Generator

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma bijective_out : Function.Bijective
    (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) := by
  rw [show (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) = id from funext Quotient.out_eq]
  exact Function.bijective_id

end Generator


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_CoindCharacter
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Induction of Artin characters

Coset sum formula (also with arbitrary representatives).
Projection formula, transitivity, etc.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type}
  [Field k]
  [Group G]
  [TopologicalSpace G]
  [Group H]
  [TopologicalSpace H]
  [IsTopologicalGroup H]
  [CompactSpace H]
  (f : G →* H)
  (ho : IsOpenMap f)
  (hc : Continuous f)
  (hi : Function.Injective f)

/-- Induced character as linear operation (on general functions,
use the fixed representatives). -/
def induce (ho : IsOpenMap f) : (G → k) →ₗ[k] (H → k) :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  {
    toFun := fun x h =>
      ∑ t : H ⧸ f.range, Function.extend f x 0 (t.out⁻¹ * h * t.out)
    map_add' x y := by
      have e := Function.extend_add f x y 0 0
      rw [zero_add] at e
      funext h
      simp only [e, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' c x := by
      have e := Function.extend_smul c f x 0
      rw [smul_zero] at e
      funext h
      simp only [e, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply] }


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGlue
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gluing support from proper subgroups

Suppose for every proper subgroup H containing the center, our additive
invariant composed with induction from H is supported through q
(i.e. on irreps, vanishes except on those factoring through q).
Two criteria for deducing global support, assuming the group is
not nilpotent:
* kernel of q central;
* a connectivity property on proper subgroups.

Both use determination from proper subgroups containing the center
(by Brauer induction from nilpotent subgroups).

In the connectivity case, choose a proper subgroup hitting the quotient,
subtract off an invariant factoring through the quotient so as to have
complete vanishing on induction from that subgroup; propagate such
vanishing down along inclusions, up along inclusions preserving image
in the quotient, and by conjugation.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G Q : Type} [Group G] [Group Q]
  {M : Type*} [AddCommGroup M]

namespace Brauer

/-- Rules for propagating vanishing. -/
structure Propagation (q : G →* Q) (P : Subgroup G → Prop) : Prop where
  down {H K} : H ≤ K → P K → P H
  twist {H K} (g : G) : (∀ x ∈ H, g*x*g⁻¹ ∈ K) → P K → P H
  up {H K} : H ≤ K → Subgroup.center G ≤ K → K ≠ ⊤ →
    K.map q ≤ H.map q → P H → P K

/-- Connectivity criterion. -/
def Glues (q : G →* Q) : Prop :=
  ∃ B : Subgroup G, Subgroup.center G ≤ B ∧ B ≠ ⊤ ∧ B.map q = ⊤ ∧
    ∀ P, Propagation q P → P B →
      ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ → P H

end Brauer


end Artin

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerSylow
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subgroup connectivity via Sylow normalizers

Inspired by Lemke Oliver and Smith (arXiv:2405.08383 §2).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Subgroup

variable {G Q : Type} [Group G] [Group Q]
  {q : G →* Q} {P : Subgroup G → Prop} (r : Propagation q P)
  {p : ℕ} [Fact p.Prime]


variable [Finite G] [IsMulCommutative Q]

/-- Condition coming from a faithful primitive representation. -/
def Centrality (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_EulerPolynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler polynomials via root multiplicity

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Euler
open Polynomial

variable {k : Type*} [Field k]

structure Good (P : k[X]) : Prop where
  eval : P.eval 0 = 1
  finite : ∀ a, P.IsRoot a → IsOfFinOrder a


open Module End

end Artin.Euler

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Local_Adic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic of normed fields

For an ultrametric normed field, we show that the topology on its valuation ring is adic
(for the ideal generated by any element of norm strictly between 0 and 1). We develop
some Hensel, integrality, DVR and residue APIs.

Open `OAI.NumberTheory.Transcendence.Arith.Local` for scoped instances, e.g. finite-module and
residue algebraicity results; see `Local.Basic`. A reminder about a Mathlib diamond:
when specializing an extension of residue fields `res K → res L` to the self-case,
the quotient `algebraMap` won't be defeq to the identity. Avoid this specialization,
or use `mapRes`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Filter IsLocalRing
open scoped Topology

/-! ### Adic topology -/

variable (p : ℕ) [Fact p.Prime]

/-! ### Integrality -/

/-! ### Residue and rank -/

/-! ### Discreteness and the unramified norm condition -/

/-- All nonzero norm values are integral powers of p; in a normed extension of
`ℚ_[p]`, equivalent to p generating the maximal ideal. -/
def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n

/-! ### Root lifting -/

end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Place_BaseField
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

section dimOne
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

lemma algebraMap_surjective_of_dimOne (h : Module.finrank F E = 1) :
    Surjective (algebraMap F E) := by
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by simp [h])
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap F E)
    ((Module.finrank_self F).trans h.symm)).mp (algebraMap F E).injective

lemma algebraMap_equivSelf (e : E ≃ₐ[F] F) (x : E) :
    algebraMap F E (e x) = x :=
  e.injective (e.commutes (e x))

end dimOne

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_SUnitDirichlet
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant S-unit theorem

For number fields, the S-units tensored with ℚ give the augmentation representation
on the S-places. We provide a family of S-units with logarithmic sign conditions
proving this; at infinity we use the ordinary units of the Mathlib proof of Dirichlet's
unit theorem. The upper bound on rank (and finite generation) follows by mapping to
divisors, with kernel the ordinary units.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

section

open NumberField Module TensorProduct Function
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Set Nat.Primes}

namespace SUnits

/-- The augmentation submodule of functions on a finite set. -/
@[expose] def zeroSum (ι R : Type*) [Fintype ι] [CommRing R] : Submodule R (ι → R) :=
  LinearMap.ker (⟨⟨fun x ↦ ∑ i, x i, by simp [Finset.sum_add_distrib]⟩,
    by simp [Finset.mul_sum]⟩ : (ι → R) →ₗ[R] R)

end SUnits
end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Kummer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Filter Topology


variable {K : IntermediateField ℚ ℂ}
  [NumberField K]
  {p n : ℕ}
  [Fact p.Prime]

/-! ## Local inertia -/

/-! ## Kummer symbol -/

variable [NeZero n]

lemma fixed_pow_one {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {y : A} (hy : y^n = 1) : g y = y := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [map_pow, hg]

lemma ratio_eq {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {x y : A} (hy : y ≠ 0) (he : x^n = y^n) :
    g x / x = g y / y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hy (he.symm.trans (zero_pow (NeZero.ne n)))
  have h : g (x / y) = x / y :=
    fixed_pow_one hζ g hg (by rw [div_pow, he, div_self (pow_ne_zero n hy)])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr hy) hy] at h
  rw [div_eq_div_iff hx hy, h, mul_comm]

/-! ## S-unit detection -/

open Idele

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Herbrand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary Herbrand quotient calculation

For abelian groups with a finite cyclic action we study the index of the
norm image in the invariants. For the applications here, H¹ vanishes,
and we show directly the invariance of this index when enlarging by
finite index. We also calculate the index on permutation modules.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Function Subgroup

variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]

/-- Action on a multiplicative abelian group. -/
abbrev MAction (G A : Type*) [Group G] [CommGroup A] :=
  G →* Monoid.End A

namespace MAction

variable (ρ : MAction G A)

/-- The invariant subgroup. -/
def fixed : Subgroup A where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, hx]

/-- Difference operator. -/
def D (g : G) : A →* A :=
  MonoidHom.id A / (show A →* A from ρ g)

variable [Fintype G]

/-- Norm endomorphism. -/
def N : A →* A where
  toFun x := ∏ g, ρ g x
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]

/-- Index of norms in invariants (zero for infinite index). -/
def h0 : ℕ := ρ.N.range.relIndex ρ.fixed

/-- Vanishing of H¹ (generator g). -/
def H90 (g : G) : Prop := ρ.N.ker ≤ (ρ.D g).range

variable (σ : MAction G B)

/-- Product action. -/
def prod : MAction G (A × B) where
  toFun g := MonoidHom.prodMap (ρ g) (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' _ _ := by rw [map_mul, map_mul]; rfl

/-- The trivial ℤ module. -/
def Z (G : Type*) [Group G] : MAction G (Multiplicative ℤ) :=
  1

/-! ### Permutation modules -/

open scoped Classical

/-- Action by permuting factors. -/
def perm (G I A : Type*) [Group G] [MulAction G I] [CommGroup A] :
    MAction G (I → A) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ • i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; simp; rfl
  map_mul' := by intros; ext; simp [mul_smul]; rfl

end MAction

namespace MAction

/-! ### Field action -/

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- Galois action on the multiplicative group. -/
def field : MAction Gal(L/K) Lˣ where
  toFun g := Units.map g.toAlgHom.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

end MAction
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Def
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Definition of the p-adic logarithm

The separate theory files prove existence and uniqueness for the defining property
(`OAI.NumberTheory.Transcendence.PadicLogarithms.LogCorrect`) and develop the API of the logarithm.
-/

section

noncomputable section

namespace PadicComplex

/-- Specification of the normalized p-adic logarithm: additive on nonzero products,
given by the usual series near 1, and killing p. Junk value 0 at 0. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

end PadicComplex
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]

lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))

lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)

variable {K}

omit p in
lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this

lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)

lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n

variable [CharZero K]

omit p in
lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add,
      add_sub_cancel_left]

omit p in
lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]

variable [CompleteSpace K] [IsUltrametricDist K]

lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]
/-- The logarithm series, used for arguments close to 1. -/
def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)

omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum

lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h

section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist

lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)

lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)

lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]

lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end

lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]

lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring

end LogTheory
end PadicComplex
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

section Extension
variable [IsUltrametricDist K]

def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp

theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl


end Extension

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

end IsLog

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Disc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The radius of convergence of the p-adic exponential. -/

section

/-- `p ^ (-1/(p-1))`. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)

variable {p K}

lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)

variable [CompleteSpace K]

lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)

variable [IsUltrametricDist K]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))

lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)

end LogTheory

end PadicComplex
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_RingOfIntegers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative automorphisms on rings of integers -/

section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

instance instSMulCommClassAlgEquivRingOfIntegers_solutions {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Profinite integers -/
abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]

namespace ZHat
open Function Topology Filter

/-- Coordinate projection. -/
def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _

@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl

lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩

lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd

lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)

/-- Reduction modulo `m` -/
def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

@[fun_prop]
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_CFT_Existence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence theorem via the Kummer case

Assume K contains a primitive n'th root of unity. For sufficiently large
finite S the S-unit group mod n injects into the product of local groups
mod n (`Kummer.exists_detects`), and the cokernel computes the idèle ray
group mod n (unramified outside S). The product has order the square
of the mod-n S-unit group, so the ray group and the S-unit group have
the same order. The latter already yields ray characters via reciprocity
on Kummer characters; hence this is exhaustive.

Then we descend the existence property through a cyclic step. Galois
characters matching a base change are invariant and therefore extend.
Matching the extension leaves a Hecke twist trivial after base change,
handled by the weaker norm-subgroup result. Applying this along a tower
cutting out further characters of the cyclotomic image concludes.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Idele Function NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : Set Nat.Primes}
  {n : ℕ} [NeZero n] {ζ : K}

/-! ### Local counts -/

abbrev powers (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).range

def atN (n : ℕ) : Set Nat.Primes := {p | p.val ∣ n}

/-! ### Global unit count -/

/-! ### Ray count -/

open Subgroup

/-! ### Saturation -/

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Cyclo_Character
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cyclotomic idèle character

Defined on ℚ then pulled back by norm. On finite units × arch at
base ℚ, take sign at ∞ divided by p-component, then extend
trivially on principal idèles. Arithmetic convention:
uniformizers at v not dividing p map to N(v).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField

variable (p : ℕ) [Fact p.Prime]

namespace CycloRat

def inf : InfinitePlace ℚ := Classical.ofNonempty

end CycloRat

open CycloRat

end OAI.NumberTheory.Transcendence.Arith.Idele
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Geometry_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-- The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

/-- Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-- Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-- Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-- Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Prime_PrimeIdeal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prime ideal theorem

Here in the form counting primes of degree 1. We need the Dedekind
zeta function (`Thesis.LTheory`) with simple pole. Use the classical
3-4-1 trick for nonvanishing on the edge. See `Tauberian` for the last
step to the natural mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter
open scoped Topology Classical

universe u

variable (K : Type u) [Field K] [NumberField K]

namespace Analytic

variable {K}

/-! ### Higher powers -/

def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))

/-! ### Residues -/

/-! ### Nonvanishing -/

end Analytic

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

def phase : AddChar ℝ ℂ where
  toFun x := Real.fourierChar x
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [AddChar.map_add_eq_mul]; rfl

lemma phase_def (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * (Complex.I : ℂ)) :=
  Real.fourierChar_apply x

@[fun_prop] lemma continuous_phase : Continuous phase := by
  simp_rw [show (phase : ℝ → ℂ) = _ from funext phase_def]
  fun_prop

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

lemma phase_eq_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase_def, Complex.exp_eq_one_iff]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun n => ?_
  rw [← mul_assoc _ _ Complex.I, mul_left_inj' Complex.I_ne_zero,
    mul_comm (n:ℂ), mul_right_inj' (mul_ne_zero (by norm_num) hπ)]
  exact_mod_cast Iff.rfl

@[simp] lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

end Thesis
open Thesis

namespace Place

lemma unitsBorelSpace (F : Type*) [GroupWithZero F] [TopologicalSpace F] [ContinuousInv₀ F]
    [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace F› = _
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]

/-- Fallback to one if a normalization is not positive.
This guard allows Haar measures to be defined before the nondegeneracy proof. -/
def positiveOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1

lemma positiveOrOne_pos (x : ℝ) : 0 < positiveOrOne x := by
  unfold positiveOrOne
  split <;> simp [*]

end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1

end Thesis
open Thesis

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Integration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integration on restricted products

`Projective μ ν`: for all sufficiently large finite blocks, projecting the measure μ
restricted to the corresponding open subgroup gives product of the local measures ν.

* `Projective.integral` — Euler product formula for pure tensors (absolute convergence).
* `projective_of_haar` turns normalization on one box into normalization on
  all large blocks, for Haar measures.

-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.RProd

open scoped RestrictedProduct ENNReal

variable {ι : Type*} {X : ι → Type*}

lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  by_contra h'
  exact hi (hS (hf.mem_toFinset.mpr h'))

variable [∀ i, MeasurableSpace (X i)]

section Projective

variable {A : ∀ i, Set (X i)}

def block (S : Finset ι) (x : Πʳ i, [X i, A i]) : (i : S) → X i := fun i => x i

def slice (S : Finset ι) : Set (Πʳ i, [X i, A i]) := {x | ∀ i ∉ S, x i ∈ A i}

variable [MeasurableSpace (Πʳ i, [X i, A i])]

structure Projective (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop where
  slice (S : Finset ι) : MeasurableSet (slice (A := A) S)
  eventually : ∀ᶠ S in atTop,
    MeasurePreserving (block S) (μ.restrict (RProd.slice S)) (.pi (fun i => ν i))

end Projective

section Haar

@[to_additive]
lemma invariant_eq_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 1) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.haarMeasure_unique k).trans
    ((congrArg (· • Measure.haarMeasure k) he).trans (ν.haarMeasure_unique k).symm)

variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]

@[to_additive AddNormalized]
def Normalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 1) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)

end Haar

end OAI.NumberTheory.Transcendence.Arith.RProd
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Positive
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Landau positivity via a closed exponential cone on the ray

If the restriction of an entire function to (1,∞) belongs to the pointwise closed
cone generated by nonnegative declining exponentials, then its derivatives on this
ray have alternating signs. Indeed even the cone is stable under negative forward
differences, hence under negative derivatives.

Combined with Mathlib's Taylor positivity, this gives an inequality between values at
0 and 2. Compare the variation for Dirichlet series in Mathlib.
-/

section
noncomputable section

open Set Filter
open scoped ComplexOrder Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau

abbrev Ray := Ioi (1:ℝ)

def term (c : ℂ) (q : ℝ) : Ray → ℂ :=
  fun x => c * (q ^ (-(x:ℝ)) : ℝ)

def cone : AddSubmonoid (Ray → ℂ) :=
  (AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}).topologicalClosure

variable {f g : Ray → ℂ}

lemma cone_closed : IsClosed (cone : Set (Ray → ℂ)) :=
  AddSubmonoid.isClosed_topologicalClosure _

lemma term_mem {c : ℂ} {q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) : term c q ∈ cone := by
  apply AddSubmonoid.le_topologicalClosure
  exact AddSubmonoid.subset_closure ⟨_,_,hc,hq,rfl⟩

lemma cone_induction (P : (Ray → ℂ) → Prop) (hc : IsClosed {f | P f}) (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (ht : ∀ c q, 0 ≤ c → 1 ≤ q → P (term c q)) (hf : f ∈ cone) : P f := by
  let S := AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}
  change f ∈ closure (S : Set (Ray → ℂ)) at hf
  refine closure_minimal ?_ hc hf
  intro g hg
  refine AddSubmonoid.closure_induction (motive := fun x _ => P x)
    ?_ hz (fun x y _ _ => ha x y) hg
  rintro _ ⟨c,q,hc,hq,rfl⟩
  exact ht _ _ hc hq

lemma cone_const {c : ℂ} (hc : 0 ≤ c) : (fun _ => c) ∈ cone := by
  rw [show (fun _ => c) = term c 1 by ext x; simp [term]]
  exact term_mem hc le_rfl

lemma cone_mul (hf : f ∈ cone) (hg : g ∈ cone) : f * g ∈ cone := by
  refine cone_induction (fun f => f * g ∈ cone)
    (cone_closed.preimage (continuous_id.mul continuous_const)) (by simp)
    (fun x y hx hy => by rw [add_mul]; exact cone.add_mem hx hy) ?_ hf
  intro c q hc hq
  refine cone_induction (fun g => term c q * g ∈ cone)
    (cone_closed.preimage (continuous_const.mul continuous_id)) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact cone.add_mem hx hy) ?_ hg
  intro d p hd hp
  convert term_mem (mul_nonneg hc hd) (one_le_mul_of_one_le_of_one_le hq hp) using 1
  all_goals try with_reducible_and_instances rfl
  ext x
  simp only [Pi.mul_apply, term, Real.mul_rpow (by positivity : 0 ≤ q) (by positivity : 0 ≤ p),
    Complex.ofReal_mul]
  ring

def ringCone : Subsemiring (Ray → ℂ) where
  toAddSubmonoid := cone
  one_mem' := cone_const zero_le_one
  mul_mem' := cone_mul

end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Psi
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]

lemma outside_finset {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i := by
  have hf : {i | ¬P i}.Finite := h
  exact ⟨hf.toFinset, by simp⟩

end Thesis
open Thesis

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Unfold
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unfolding along a discrete subgroup

Existence of exact measurable fundamental domain (using `MixedTate.Rankin.exact_tile`).
Unfolding the periodization of an integrable function.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

@[to_additive unfold_periodize_add]
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne

section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[to_additive shift_add]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩

end

end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_PeriodRelations_Frobenius_CharacterSums
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character sums at primes

Extends `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic` from trivial to
all finite order Hecke characters. We show `Boundary` (of `PIT.Tauberian`)
for any prime coefficient function built, outside a finite set, as a linear
combination of character sums with total trivial-character coefficient 1.
The key of course is that nontrivial characters have nonvanishing L on
the 1-line. We adapt `Analytic`'s proof code throughout.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

open Arith Filter
open Arith.Prime.PIT
open Arith.Prime.PIT.Analytic (R )
open scoped Classical Topology

universe u

variable {K : Type u} [Field K] [NumberField K]

def summand (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)

/-! ### Higher powers -/

/-! ### Residues -/

/-! ### Nonvanishing -/

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_CAT_PointedLimit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

namespace UL

/-- Eventual boundedness of distances. -/
def Near (U : Ultrafilter ι) (x y : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ C

@[refl] theorem Near.refl (x : ∀ i, X i) : Near U x x :=
  ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

@[symm] theorem Near.symm : Near U x y → Near U y x := fun ⟨C, h⟩ =>
  ⟨C, h.mono fun _ h => (dist_comm ..).le.trans h⟩

theorem Near.trans : Near U x y → Near U y z → Near U x z :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, (h.and h').mono fun i hi =>
    (dist_triangle _ (y i) _).trans (add_le_add hi.1 hi.2)⟩

theorem Near.tendsto (h : Near U x y) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (limUnder (U : Filter ι)
      (fun i => dist (x i) (y i)))) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => dist (x i) (y i)) (hC.mono fun _ hi => ⟨dist_nonneg, hi⟩)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

structure Pre (U : Ultrafilter ι) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : Near U val o

def preDist (x y : Pre U o) : ℝ :=
  limUnder (U : Filter ι) (fun i => dist (x.val i) (y.val i))

lemma tendsto_preDist (x y : Pre U o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter ι) (𝓝 (preDist x y)) :=
  (x.bound.trans y.bound.symm).tendsto

instance instPseudoMetricSpacePre : PseudoMetricSpace (Pre U o) where
  dist := preDist
  dist_self x :=
    tendsto_nhds_unique (tendsto_preDist x x) (by simp)
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_preDist x z)
    ((tendsto_preDist x y).add (tendsto_preDist y z))
    (Eventually.of_forall fun i => dist_triangle (x.val i) (y.val i) (z.val i))

end UL

/-- The pointed ultralimit. -/
def UL (U : Ultrafilter ι) (o : ∀ i, X i) := SeparationQuotient (UL.Pre U o)

namespace UL

instance instMetricSpace : MetricSpace (UL U o) := inferInstanceAs (MetricSpace (SeparationQuotient _))

def Near.pt (h : Near U x o) : UL U o := SeparationQuotient.mk (Pre.mk x h)

variable {a b : UL U o}

/-- Representation relation. -/
def Lim (x : ∀ i, X i) (a : UL U o) : Prop :=
  ∃ h : Near U x o, h.pt = a

theorem exists_lim (a : UL U o) : ∃ x, Lim x a := by
  obtain ⟨z, hz⟩ := SeparationQuotient.surjective_mk a
  exact ⟨z.val, z.bound, hz⟩

def rep (a : UL U o) := (exists_lim a).choose

/-- Countable incompleteness (not just non-principality). -/
class Free (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

end UL

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

abbrev Vec := EuclideanSpace ℝ (Fin 2)

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

/-- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n+1)

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    #(grid ι n) = n ^ Fintype.card ι := by simp [grid]

section Positions

variable (v : ι → Vec)

/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : Vec := ∑ i, ((x i : ℝ) / n) • v i

def extent : ℝ := ∑ i, ‖v i‖

end Positions

section Cells

variable {b : ℕ}

/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

end Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : ∃ k : ℕ, n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)

/-- Reciprocal length. -/
def Batch.h : ℝ := (r.n:ℝ)⁻¹

/-- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side : ℕ := r.n*r.n

/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N : ℕ := r.side * b.n

/-- Smoothing length (for the lower bound). -/
def L : ℕ := r.n * b.n

/-- Trimmed side, after removing a strip to allow smoothing. -/
def core : ℕ := N r b - L r b

lemma Batch.pos : 0 < r.n := by have := r.two_le; omega

lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos

lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos

lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real

lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le

lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos

lemma Batch.n_mul_h : (r.n:ℝ) * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'

lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos

def Batch.of (k : ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1, rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)

open Filter Topology

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

def boxZero : BP ι n := ⟨0, zero_box _⟩

instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

def clip (n : ℕ) (x : ι → ℕ) : BP ι n :=
  if h : x ∈ box ι n then ⟨x,h⟩ else boxZero

lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
abbrev Cell (r : Batch) := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary (r : Batch) := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden (r b : Batch) := BP ι (N r b)
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

def anchor (x : ι → ℕ) : Boundary ι r := .inl (clip _ x)

def far (i : ι) : Boundary ι r := .inr (some i)

/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}

lemma ref_anchor (v : ι → Vec) (hx : x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit (r) (v : ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos, refPos]

/-- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι) : Boundary ι r :=
  anchor r (c.val + z.val)

abbrev Posts (b : Batch) (c : Cell ι r) :=
  Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/-- Legs of a full scaffold label. -/
def span (b) (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Displacement
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable {x : ι → ℕ}
  (i j : ι)

def reach (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t*t

def err (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v)^2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

variable [Space X]

def lossBound (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2 + (reach v i t)^2 - 2*‖v i‖^2 + 4*err v i t)

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

def billBound (v : ι → Vec) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

@[fun_prop] lemma continuous_billBound (v : ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def mid (f g : Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x + y))) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Rigidity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inner product rigidity

Two crossed placements force the dual parallelogram law (using differentiability
and convexity), and hence every compatible norm comes from an inner product.
See `ShiftedCrossingCost.innerProductSpace`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Shorten

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
@[expose] def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

end

end

end

section -- DualNorming

/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Sector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- OAI/Geometry/HyperbolicGroups/Basic

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

end

section -- Sector

open Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization in geodesic metric spaces

A compactness argument. Every finite seed metric in the family embeds into
a Busemann convex geodesic metric space with all finite configurations in
the family. This lets us access the sector geometry of the release.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {I J : Type}

/-- All finite samples belong to F. -/
@[expose] def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)

/-! ## Compactness -/

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Geodesic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval

variable {K S T : Type} [Field K]

/-! ### Compactness construction of geodesic hulls
Variation of the construction in WireGeometry.Realize, keeping prices.
-/

inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)

open Term

def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1

/-! ### Joint convexity of price -/

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_Cube_Scaffold
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

/-- Surface scale. -/
def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

/-- Total label count divided by J. -/
def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

variable {K ι r b}

namespace Challenge

lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

end Challenge

/-! ### Smoothing controls prices -/

variable {X : Type}

/-- Fill in hidden positions. -/
def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

open CAT

end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorHeight_FiniteGeneration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite generation and grouping words into blocks
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

/-- Nonnegative-weight lines of a finitely generated inventory. -/
def cut (w : M →* Multiplicative ℤ) (P : Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P.mul_mem hx hy, by rw [map_mul, toAdd_mul]; exact add_nonneg h k⟩

variable {A : Type*}

/-- A scheme for extending evidence from letters to words, with two
parameters: available tokens (of type A), and a bit overhead.
The same tokens may be reused; the bit overhead adds. -/
structure Batch (P : M → Set A → ℝ → Prop) : Prop where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one : P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x*y) s (b+c)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorHeight_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global estimates

For the height obstruction we use all Archimedean embeddings, charging
log Frobenius norm there, and just one extra column, dyadic, charging
(integral) levels of entrywise divisibility, localized away from odd
denominators. All rates in bits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor
variable {K : Type} [Field K]

/-- Archimedean and dyadic columns. -/
abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)

/-- At most 2^a in dyadic absolute value, using coarse integer thresholds. -/
def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)

section

variable [NumberField K]

/-- Mean tax, averaging Archimedean with dyadic. -/
def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))

end

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or dyadic divisibility) bound. -/
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2

/-- Integral throughout. -/
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n+1))

/-! ### Bonds and their liquidity -/

universe u

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

section
variable {X Y : Type}

/-- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

end

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Bridge theorem and its height input
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped BigOperators

/-- Dyadic smallness, using integral levels. -/
def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_ThermalPrice_Operator
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Euclidean and operator norm basics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

@[fun_prop] lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

end Layers

/-! ## Explicit-layer API -/

variable {α : Type*} [LinearOrder α]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Wave
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

section

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real

namespace OAI.NumberTheory.Transcendence.Wave

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

def a : ℝ := (2*π)⁻¹

def H : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | k+2 => fun x => x * H (k+1) x - (k+1 : ℝ)*a * H k x

variable (k : ℕ)

def gaussian (x : ℝ) := Real.exp (-π*x^2)

/-- Hyperbolic wave. -/
def G (y x : ℝ) := H k (x+y) * (gaussian x * gaussian y)

/-! ## Mellin transform -/

open Set

end OAI.NumberTheory.Transcendence.Wave
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Top index of interest (cable volume). -/
def peak : ℕ := 10^1000

/-- A faraway constant; convenience for generic order-of-growth estimates. -/
def horizon : ℕ := 10^5000

structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1

namespace Scale

variable (s : Scale)

abbrev n := s.B peak
abbrev L := s.B 1000000
def N := 2 ^ s.L
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev D := s.N ^ 2

theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large

theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large

theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]

theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]

theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)


theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]

theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]

theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)

theorem B_mono : Monotone s.B := s.B_strictMono.monotone

theorem n_pos : 0 < s.n := s.B_pos _

theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)

theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)

end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_BoundCore
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Lemmas for the `diag_bound` tactic. Internal use only.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Repr, Inhabited

@[expose]
def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))

noncomputable section

variable (s : Scale)

/-- The monomial denoted by a grade. Irreducible, to prevent attempts
to evaluate enormous powers during definitional equality checks. -/
opaque evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨_, fun _ => rfl⟩

def v (g : G) : ℕ := (evalBundle s).val g

theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g

theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy

theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> first | (with_reducible_and_instances rfl) | (rw [← s.B_mul, Nat.one_mul])

theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small

theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N

theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt

theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]

@[expose] def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩

theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl

@[expose] def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩

theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]

@[expose] def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩

theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]

@[expose] def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)

theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h

theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'

theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'

theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _

theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'

theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h

theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'

theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')

/-- Upper log estimate for a sum, with a common grade bound for both summands. -/
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'

theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl

theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b

theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

abbrev Signals (σ : Type) := Set (σ → Bool)

/-- Available bits (constants are available free of charge). -/
def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}

def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))

def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val

attribute [instance] Codec.finite

/-- Raw bits. -/
def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i

namespace Codec

variable {β : Type} (c : Codec α)

def len : ℕ := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i

def src : Signals α := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)

/-! ### Codecs -/

def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val (f b)
  inj := c.inj.comp hf

def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective

def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective

def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))

def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)

def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))

def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)

end Codec

theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))

def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]

def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)

abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}

theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]

def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))

/-! ### Monotonicity and composition -/

variable {S D E : Signals σ} {w k : ℕ}

theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb

theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]

namespace Makes

theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs

theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left

theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)

theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem refl : Makes w S k S := .stop Set.subset_union_left

theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)

theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))

theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)

end Makes

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

namespace Bit
variable {b : σ → Bool}

theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk

theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))

theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h

theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h

theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb

theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩

theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩

end Bit

namespace Test
variable {P : σ → Prop}

theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk

theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _

theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h

theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)

end Test

theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)

namespace Digits
variable {x : σ → ℤ}

theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk

theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _

end Digits

namespace Codec.Easy
variable {c : Codec α} {x : σ → α}

theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk

theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _

end Codec.Easy

theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c

namespace Codec.Fast
variable {c : Codec α}

theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩

end Codec.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLLogic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h

theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit

variable {a b c : σ → Bool}

theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _

theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

end Bit

namespace Test
variable {P Q : σ → Prop}

theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)

theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)

theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S

theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq

theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl

theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl

theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..

theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩

theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩

section Comp
variable {c : Codec τ} {y : σ → τ}

/-- Composition. -/
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g

end Comp

section CompWord
variable [Finite I] {u : σ → I → Bool}

theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g

end CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩

theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩

theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩

theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..

theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])

/-! ### Decisions -/

theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)

theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩

theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu

theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu

@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)

/-! ### Repacking -/

@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl

theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)

theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)

/-! ### Product -/

@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩

theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1

theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2

theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

/-! ### Array -/

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}

@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]

theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩

theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())

/-! ### Tagged sum -/

@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  exact (len_restrict (c := c.option.prod d.option) _ _).trans (by simp)

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLArithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)

namespace Low

variable {x y : σ → ℤ}

theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h

theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h

theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)

theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩

theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)

theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)

def parity (a b c : Bool) : Bool := xor (xor a b) c

end Low

/-! ### Signed arithmetic -/

namespace Digits

variable {x y : σ → ℤ}

theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)

theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx

theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)

end Digits

namespace Codec

@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

end Codec

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)

namespace NDigits

variable {x y : σ → ℕ}

theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _

end NDigits

/-! ### Unsigned words -/

namespace Codec

@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _

end Codec

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

namespace Codec

theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))

theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩

/-! ### Signed words -/

/-! ### Packing and ordering -/

variable (c : Codec α)

def pos : c.idx ≃ Fin c.len := Finite.equivFin _

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'

def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

abbrev Port := Fin 4
abbrev Dart (V : Type) := V × Port

variable {I V W α β : Type}

abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)

@[ext] structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

/-- Local environment of a vertex: its own label and the four peer labels with their ports.
Stub peers are flagged only implicitly, which works well with name-injective labels. -/
@[ext] structure Env (α : Type) where
  self : α
  nbr : Port → α × Port

def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩

@[simp] theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl

@[simp] theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl

def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩

namespace Map

variable (G : Map V)

@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d

def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩

@[simp] theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl

@[simp] theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl

def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y

def Reach := Relation.ReflTransGen G.Adj

def Preconn := ∀ x y, G.Reach x y

variable {G} {x y z : V}

@[refl] theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl

@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x

theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih

theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))

def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]

theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]

theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]

def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

abbrev Plane := ℚ × ℚ

def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum

def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]

def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v

/-- Flow with given exposed darts (elsewhere, stubs have zero). -/
structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d

/-- Disk identity (used with boundary a duplicate-free list of stubs). -/
def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)

/-- A connected disk with numbered terminals, using port zero at each. -/
structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))

namespace Panel

variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)

def root (i : Fin b) : V := (h.each i).exists.choose

theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec

theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)

theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])

@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])

end Panel

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

/-! ## Flow identities -/

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)

abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)

def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)

def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))

include hinj in
theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)

theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dite_eq_right hd

theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)

theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd

def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- See file header. -/
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup

attribute [instance] row_fin coord_fin coord_ne key_fin

end Soup

namespace Scale

variable (s : Scale)

abbrev Pin := Fin (s.D+1)

abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j

theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskCable
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map

variable (s : Scale)


def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))

theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective

def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩

theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]

variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))

def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)

theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))

def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive


/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

namespace Map

variable {I V : Type}

open Classical in
/-- Arcs of a simple cluster graph on clusters in `s`. -/
def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2

@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]

def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)

def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}

end Map

/-- The separator specification. -/
structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k

structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K

attribute [instance] SepScheme.finite


/-! ## Related local certificates -/

/-- Certifies connectivity and assigns unique names. -/
structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true

attribute [instance] NameScheme.finite

/-- Provides every vertex the total of local contributions. -/
structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ

  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u

attribute [instance] SumScheme.finite

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals

-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0

attribute [instance] PanelCert.finite

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskWindow
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub

namespace Window
open Map

attribute [instance] finite nonempty

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

abbrev Socket (K : Type*) := K × K

variable {K K' X : Type*} {V W : Type}

/-- Swap-invariance of a multiset of sockets. -/
def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s

/-- Read socket marking from records. -/
abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) : K :=
  sock (f d.1) d.2

/-- Realization of the sockets by a graph. -/
def Map.Match (G : Map V) (s : Dart V → Socket K) : Prop :=
  ∀ d, s (G.flip d) = (s d).swap

@[simp] theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl

theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarKnit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See `Spec` for its use.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Public acceptance conditions with an exponent coordinate. -/
structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

namespace CostGate

variable {D : Type}

def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d

def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ

end CostGate

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SoupFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_equiv _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_option _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_restrict _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_subtype _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

/-- A point mass in a charge vector. -/
def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0

@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]

namespace Codec

variable {C : Type} {σ : Type}

/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)

/-- Can emit sparse charges at cost budget `k`. -/
def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)

end Codec

/-! ## Emission calculus -/

namespace Codec

variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}


namespace Emissions

variable {I : Type} [Fintype I]

/-- Increasing cost budget. -/
def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec

/-- Empty activity on arbitrary index set (if there is a destination). -/
def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp

/-- Concatenate emissions without changing the per-slot cost. -/
def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)

def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm

end Emissions

namespace Emits

/-- Uniform arity (add amount-zero slots if necessary). -/
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'

end Emits
end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Host
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev Invoc := s.Header × s.Cables

abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := fin _
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_MesoSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_signed _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_tiny _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ### Environment codec -/

namespace Codec

def port : Codec Port := Codec.fin 4

def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}

@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide

@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]

end Codec

/-! ### Specification -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local rules and open partition functions

A rule per vertex and port matching by the map specify a summation.
Each vertex chooses one of finitely many states, which determines
its weight in the product, as well as its messages. Across each edge
the two message pairs must match, in opposite order.

An open map has certain designated stubs called legs. Its partition
function depends on the messages there. On stubs not designated, the
message must match itself.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Single-vertex rule. -/
structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

structure Loom (s : Scale) where
  /-- Vertex label alphabet. -/
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1

namespace Loom

attribute [instance] finite finiteD

variable {s : Scale} (L : Loom s) {V : Type}

def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)

structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

/-! ## Charges -/

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseABus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Kit on a hypercube as a loom

Take a single compiled slab (a kit) for the local tensors of a host.
Unpack configurations of this kit placed at each processor. The goal
is one single loom for this large assembly.

* Vertex records are kit records stamped with a header (processor, input
  bit at that processor, pin).
* Besides carrying kit charges/exponents (with affine corrections), they
  mark inputs. We input the pid and bit via the root (terminal 0).
* The map weaves each kit, also matching across cables at terminals.
  In particular **cable data never needs to be named all at once**
  anywhere in this loom description.
* A configuration should describe a full "deal": a joint call (pin and
  wiring) and a kit configuration at each processor, satisfying the
  global cost gate.

This file implements the loom and bookkeeping on deals; correctness of
weaving is established separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Scale

variable (s : Scale)

abbrev headerLen := s.headerCodec.len

/-- Number of terminals each processor. -/
abbrev arity := s.headerLen + s.L*s.n

def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  s.headerCodec.val h ((Finite.equivFin _).symm i)

def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i

abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j

def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

@[simp] theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]

@[simp] theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]

theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩

/-- Joint pin, wiring. -/
abbrev Call := s.Pin × s.Wiring

def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)

/-- Invocation at one processor. -/
def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)

def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)

def origin : s.pid := fun _ => false

/-- Exponent from the pin. -/
def shift (i : s.Pin) : ℤ := -(i.val : ℤ)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SoupCalculus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {c : Codec C} {q : σ → C → ℤ}

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

end Codec.Emits

/-! ### Case splits on tagged codecs -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


