-- Prove2me | Definitions.hex_83.hex_6d.Def_OAIQ845VU008
-- name    : OAIQ845VU008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T05:58:58.144677+00:00
-- url     : https://prove2.me/theorems/836d597f-51a7-55f3-8b3a-0bc00e16c7b1
-- title:
--   Definitions bundle OAIQ845VU008 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 751 declarations of OpenAI's Lean: 660 definitions, 20 inductive types or structures, 6 instances, 64 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.ABC.Polar.Cube.closed`, `OAI.NumberTheory.ABC.Polar.Cube.divergence`, `OAI.NumberTheory.ABC.Polar.Cube.lap`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.delta`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.family`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.joint`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.plusSpace`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.project`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.stack`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.transported`, `OAI.NumberTheory.ABC.Zero.pulse`, `OAI.NumberTheory.Transcendence.Batcher.pulseBlock`, `OAI.NumberTheory.Transcendence.IsBC.extend`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.approxPoly`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.countCoefficient`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.scaledCutoff`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.scaledShift`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.split`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tag`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Legal`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.box`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.exponent`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.exterior`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.notes`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.padded`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.pin`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.row`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.LowRank`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.pair`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Bdy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Joint`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Msg`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.All`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.AuxΩ`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.Color` and 640 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Polar_LinearPotential`, `ABC_Transport_HermiteLeakage`, `ABC_Zero_Tangent`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_Proj_Extension`, `Transcendence_Geo_QC_BaseChangeExact`, `Transcendence_Geo_Wedge_Basis`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Shared_TensorPower`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_WireGeometry_Comparison`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Kirsz`, `Transcendence_Tensor_WireGeometry_Realize`, `Vojta_Comparison_Counting`, `Vojta_Geometry_ArithmeticJacobian_HeightCriterion`, `Vojta_Geometry_ArithmeticLimit_Basic`, `Vojta_Geometry_ArithmeticLimit_Places`, `Vojta_Geometry_Counting_ContactIndicator`, `Vojta_Geometry_Counting_Discriminant`, `Vojta_Geometry_Counting_LocalProperties`, `Vojta_Geometry_Counting_Model`, `Vojta_Geometry_Counting_TruncatedCount`, `Vojta_Geometry_Height_Ultrapoint`, `Vojta_Geometry_InvariantTheory_LeviInvariant`, `Vojta_Geometry_InvariantTheory_Matrices`, `Vojta_Geometry_InvariantTheory_OptimalWeight`, `Vojta_Geometry_InvariantTheory_Separation`, `Vojta_Geometry_InvariantTheory_TensorCertificate`, `Vojta_Geometry_InvariantTheory_TensorCoordinates`, `Vojta_Geometry_LogDifferential_FieldTower`, `Vojta_Geometry_Logarithmic_NormalCrossings`, `Vojta_Geometry_Logarithmic_ParameterProduct`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Scheme_Image`, `Vojta_Geometry_Scheme_Separated`, `Vojta_Geometry_Slope_JacobianEnvelope`, `Vojta_Geometry_Slope_TangentMetric`, `Vojta_Geometry_WittDifferential`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_HermiteMatrix`, `Vojta_Unbounded_LinearForms_Central_Grid`, `Vojta_Unbounded_LinearForms_Encoding_Denominators`, `Vojta_Unbounded_LinearForms_Encoding_SmallGenerators`, `Vojta_Unbounded_LinearForms_Encoding_SmallQuotient`, `Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients`, `Vojta_Unbounded_LinearForms_ExceptionalPolynomial`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Curves`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Transport`, `Vojta_Unbounded_LinearForms_JetCount_Degree`, `Vojta_Unbounded_LinearForms_JetCount_Divisibility`, `Vojta_Unbounded_LinearForms_JetCount_Exponents`, `Vojta_Unbounded_LinearForms_JetCount_InitialPolynomial`, `Vojta_Unbounded_LinearForms_JetCount_SharedFactors`, `Vojta_Unbounded_LinearForms_JetCount_SimultaneousTests`, `Vojta_Unbounded_LinearForms_JetCount_Substitution`, `Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual`, `Vojta_Unbounded_LinearForms_ProbePlan_Construction`, `Vojta_Unbounded_LinearForms_ProbePlan_Format`, `Vojta_Unbounded_LinearForms_ProbePlan_SizeBounds`, `Vojta_Unbounded_LocalRadical`, `Vojta_Unbounded_Transfer_JacobianInequalities`, `Vojta_Unbounded_Truncated_OpenBound`.
--
--   **Imports.** It imports the published bundle `Def_VojtaUnbounded`; the bundles `OAIQ845VU000`, `OAIQ845VU001`, `OAIQ845VU002`, `OAIQ845VU003` and `OAIQ845VU004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU012`, `OAIQ845VU013`, `OAIQ845VU014` and `OAIQ845VU015`; the statements `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_s845`, `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_jet_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.expandAt_rename_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.hasse_of_trunc_s845`, `OAI.NumberTheory.Vojta.Unbounded.relativeJacobianBound_of_rationalJacobian_s845` and `OAI.NumberTheory.Vojta.Unbounded.truncatedHeight_of_relativeJacobian_s845`; the proofs of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting_s845`, `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_jet_s845` and `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.expandAt_rename_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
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
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Divisibility.Lemmas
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
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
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
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Localization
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
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_04.hex_6e.Def_OAIQ845VU000
import Definitions.hex_92.hex_03.Def_OAIQ845VU001
import Definitions.hex_37.hex_00.Def_OAIQ845VU002
import Definitions.hex_6f.hex_39.Def_OAIQ845VU003
import Definitions.hex_ff.hex_ce.Def_OAIQ845VU004

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearPotential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul exactness in degree one

We'll solve Dⱼ v = yⱼ (where Dⱼ is `down A j`) simultaneously
for all j, working in a finite-dimensional rational vector space.
Here y is a closed 1-form, i.e. satisfies the compatibility
conditions Dⱼ yₗ = Dₗ yⱼ, supported on one low layer of the cube.
By Laplacian positivity, the map from closed 1-forms to closed
1-forms given by divergence followed by gradient is injective.
Thus it's surjective and we can integrate y to v.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)

/-- Closed 1-forms supported on layer d. -/
def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l]

variable [Fintype J]

def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteLeakage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

variable (m : ℕ)

/-- Stack samples slot-by-slot for vector-valued polynomials. -/
def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))

/-- Slotwise sum of enlarged packets. -/
def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)

/-- Sampled after translation; required to be in `plusSpace` before translation. -/
def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)

/-- Shift the lifts by monomials, keeping total degree below the sample count. -/
def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩

/-- Joint space bounding the columns of the discrepancy. -/
def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t

def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _

def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ845VU.ABC_Zero_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

section
variable [DecidableEq σ]

def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0

end

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

variable {R : RingSh S}

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

instance instHasSMulConst (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_Extension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-to-global extension lemma

On a qcqs open, suppose that on sufficiently small qc opens the restriction of
sections to the part lying in `D` is bijective after passing to the colimit over
"multiplication by f" (application of a fixed stalkwise family of transition
maps, possibly changing the sheaf between stages). Then the same holds globally.

Used with quasi-coherent modules and their twists by powers of a line bundle,
transition maps multiplication by a section of that line, and `D` its nonvanishing
set.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {A : X → Type*}

namespace TwistExtension

variable {a : ℕ → TopSheets A} {f : ℕ → ∀ x, A x → A x} {U D : Set X}

def Ext (a : ℕ → TopSheets A) (f : ℕ → ∀ x, A x → A x) (k : ℕ)
    (s : ∀ x, A x) (D V : Set X) (n : ℕ) : Prop :=
  ∃ t, (a (n + k)).RegOn V t ∧ ∀ x ∈ V ∩ D, t x = f n x (s x)

end TwistExtension

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

end Algebra

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Wedge_Basis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}
instance instFree [Module.Free R M] : Module.Free R (Wedge R n M) :=
  exteriorPower.instFree _ _

instance instFinite [Module.Finite R M] : Module.Finite R (Wedge R n M) :=
  exteriorPower.instFinite

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_Batcher
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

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

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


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

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_TensorPower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete tensor powers

API specializes `MatrixApprox.piKronecker` to all factors the same.

* `tmat d A`: tensor-power matrix for slots indexed by `d`.
* `tspace d V`: submodule generated by pure tensors from `V`.
* `tLie d A`: infinitesimal action as a sum of slot terms.
* `flatten`: equivalence from tensors of tensors to tensors.

See `Shared.TensorWedge` for alternating tensors, `Shared.TensorAnalysis` for calculus.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)

end OAI.NumberTheory.Transcendence.TPower
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

instance instFiniteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom

/-! ### Monotonicity and composition -/

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Runs

variable {D : Type} {M b : ℕ} (r : Runs D M b)

variable [NeZero b]

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

variable [NeZero b]

section Proof

variable [Fintype V]
  (t : V → Option (Fin b))
  (hr : ∃! v, t v = some 0)

include hr

omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {V : Type}

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Soup

variable {s : Scale} (S : Soup s)

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

end Soup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

set_option maxRecDepth 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))
    (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 700) (instOfNatNat (nat_lit 700))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat
    (nat_lit 15)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334))))))

/-! ## Casting admissibility (except sorting) as cargo -/

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

set_option maxRecDepth 4000000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by 
                                          exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) c)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

set_option maxRecDepth 4000000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by 
                                            exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩)

end

/-! ## Legal payloads -/

set_option maxRecDepth 4000000 in
def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by 
                                                                               exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

set_option maxRecDepth 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by 
                                        exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

set_option maxRecDepth 4000000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by 
                              exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchCrossing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Crossing

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

/-- Bounded signal. -/
abbrev Msg (w : ℕ) := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

variable {d : ℕ}

/-! ## Cut compression -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {X Y : Space} {α β : Type}

variable {N : ℕ}

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x

variable {S}

/-- Fat strand at width k. -/
def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

/-- Polygon with N sites and s terminals. -/
structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

open Classical in
def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w s k : ℕ}

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

namespace Spot
variable (spt : P.Spot k)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-- Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

/-- The coordinate sequence maps onto the nonzero support. -/
def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

end Sorted

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

/-- Group row-count bound. -/
abbrev block := s.B (10^950)
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (10^960)
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

end Starter

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

abbrev port := Codec.fin 4

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

variable (s : Scale)

set_option maxRecDepth 4000000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (by rename_i ec_h0; exact (@Nat.le_trans (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

end Wires

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

variable {R : A → A → Prop} {u x y z a b : A}

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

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

/-! ### Comparison -/

/-! ### Price extension -/

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

/-- Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

/-! ### Special cases of extension -/

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-- If f preserves product, 1 and join, and reflects preorder, prices extend along f,
provided the image contains an order unit. -/
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

/-- Suppose `r` is multiplicative (but needn't respect joins) and agrees with an old price
on old resources. We want to extend this price and stay bounded above by `r`. The key
assumption is "relocation": a way `M` of moving new resources to old ones, closed under
joins, with

* transfer: if an old resource is dominated by a new one, and the latter is moved to an old
  resource, it still dominates (for the old preorder);
* each new resource can be moved cheaply: at old price at most the `r`-value.

We use this for `r` a convex combination of two prices (taking the cheaper of two movements). -/
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

end Raw

/-! ### Commutative monoid -/

/-! ### Bounds -/

/-! ### Allowed objects -/

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {I J : Type}

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- Strict violation of the four-point condition. -/
def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- An extra condition to be preserved while inserting new points.
The condition can depend on an arbitrary marking of sites parametrized by A. -/
structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t

/-- Results in the purely metric part of the argument. -/
class MetricResults : Prop where
  /-- Kirszbraun-type theorem with extra constraints. If the allowed
  distances are majorized by planar distances (with a fixed factor),
  more points can be added preserving the majorization. -/
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  /-- A non-tree metric gives rise to planar metrics. -/
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {F : Family}

/-! ## Compactness -/

open Term

def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison geometry

We derive squared-distance comparison and obtain a plane from non-treeness.
We streamline the blow-up argument. Rather than classifying tangent cones,
we tighten a finite configuration (preserving specified lengths, shortening
the others). Minimality then forces radial scaling to be exact. The release's
sector geometry and norm rigidity identify sectors as Euclidean; a length
comparison glues the sectors at the comparison point.

The sector-to-linear-space argument follows in part the release's
`SectorQuadratic`; here we also track admissibility and dimension.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {F : Family}

def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))

/-! ## Sector geometry -/

/-- Two consequences of realizing the lengths in a Euclidean sector. -/
structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2

variable {X : Type} [MetricSpace X]

/-! ## Tightening a finite configuration -/

variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}

/-- Cannot shrink the metric preserving distances from o and the edge xy. -/
def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d

/-! ## Gluing two sectors -/

/-! ## Results -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type}

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Kirsz
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Kirszbraun extension with auxiliary constraints

Here is a simple proof from CAT(0) comparison. For one more point, first
allow its majorizing Euclidean position to vary. Feasible positions form a
closed set. For an active constraint we can move the position *towards*
that site by moving the added metric point along a geodesic; this follows
from CAT(0) comparison. At a position closest to a given target, therefore,
the squared distances to all active sites have nonnegative directional
derivative towards target. Thus if we are not at target we can move
a little towards target (with no change to the metric), contradiction.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Insert

-- just a predicate on positions and metrics
def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

end Insert

open Function

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_Discriminant
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

/-- Data of an arbitrary proper model used in defining the counting function.
No flatness assumptions. -/
structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

attribute [instance] ReductionModel.proper

namespace ReductionModel

variable {π : X ⟶ Sp K}

/-- Closure of D on the model. -/
def boundary (M : ReductionModel π) (D : Set X) : Set M.Y :=
  closure (M.j '' D)

variable {F : Type} [Field F] [NumberField F]

/-- Does x meet the boundary at w, excluding places over M.S?
We use existence of an extension; in fact when w is good there is
a unique extension and we are testing if its center is in the
closure. -/
def contact (M : ReductionModel π) (D : Set X) (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ M.S ∧
  ∃ y : M.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = M.j.pt x ∧
    y.support ∈ M.boundary D

/-- Reduced boundary count N^(1). Normalization: `absNorm` is
`#κ(w)`; divide by `[F:ℚ]`. Used away from D so sum is finite. -/
def count (M : ReductionModel π) (D : Set X) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if M.contact D x w then Real.log w.asIdeal.absNorm else 0) /
  Module.finrank ℚ F

end ReductionModel
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Scheme_Separated
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A few basic facts for uniqueness of extensions. -/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

-- cf. Transcendence.Geo.Deligne.Density (dominant_sp_map)
lemma dominant_Sp (f : A →+* B) (hf : Function.Injective f) : IsDominant (Sp.map f) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma pt_unique [X.IsSeparated] [_root_.IsReduced A] {x y : X.pt A}
    (f : A →+* B) (hf : Function.Injective f) (h : x.map f = y.map f) :
    x = y :=
  have := dominant_Sp f hf
  Scheme.pt.ext (ext_of_isDominant (Sp.map f) (congrArg Scheme.pt.hom h))

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_ContactIndicator
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace ReductionModel

variable (M : ReductionModel π) (D : Set X) (x : X.pt F)

omit [NumberField F] in
lemma base_j (a : countingBase M.S) :
    (M.model.pt (M.j.pt x)).toRingHom a = (π.pt x).toRingHom a := by
  rw [← Scheme.pt.pt_comp, M.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  rfl

lemma frac : IsFractionRing (countingBase M.S) K := by
  infer_instance

lemma preimmersion : IsPreimmersion M.j := by
  let := M.frac
  refine MorphismProperty.of_isPullback (P := @IsPreimmersion) M.pb.flip ?_
  exact IsPreimmersion.of_isLocalization (S := K) (nonZeroDivisors (countingBase M.S))

lemma preimage_boundary (hD : IsClosed D) : M.j ⁻¹' M.boundary D = D := by
  let := M.preimmersion
  rw [boundary, ← M.j.isEmbedding.isInducing.closure_eq_preimage_closure_image, hD.closure_eq]

end ReductionModel

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_TruncatedCount
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interface for truncated counting functions. -/

section

open CategoryTheory Limits AlgebraicGeometry Filter NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

/-- Existence of an integral proper model over the ring of integers. -/
def ProperModelExists : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X],
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (p : Y ⟶ Sp (𝓞 K)),
      IsProper p ∧ ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K))

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_LocalProperties
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting conventions: supplementary certificate

`CountSpec` provides model existence, finite support and
the bounded comparison when changing choices. In the definition of
contact at places not above S, the valuative extension exists
uniquely and one tests if its closed point maps into the boundary
(`ReductionModel.extension`, `contact_iff` in `Counting.ContactIndicator`).

Here we include supplemental checks:

* the valuation ring used for this test is indeed the localization
  at w;
* the absolute norm equals the cardinality of its residue field;
* proper models exist even with the narrower convention of
  demanding flatness and integrality.
-/

section

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

structure CountCertificate : Prop where
  localization {F : Type} [Field F] [NumberField F] (w : FinPlace F) :
    ∃ _ : Algebra (𝓞 F) (w.valuation F).valuationSubring,
      IsScalarTower (𝓞 F) (w.valuation F).valuationSubring F ∧
      IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal
  residue {F : Type} [Field F] [NumberField F] (w : FinPlace F) :
    Finite (IsLocalRing.ResidueField (w.valuation F).valuationSubring) ∧
    w.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField (w.valuation F).valuationSubring)
  strict_model {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (S : Finset (FinPlace K)) :
    ∃ M : ReductionModel π, M.S = S ∧ Flat M.model ∧ IsIntegral M.Y
  flat {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}}
      [Nonempty X] [IsIntegral Y] (π : X ⟶ Sp K) (p : Y ⟶ Sp (𝓞 K)) (j : X ⟶ Y)
      (pb : IsPullback j π p (Sp.map (algebraMap (𝓞 K) K))) :
    Flat p

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Scheme_Image
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheme-theoretic images
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem isIntegral_image [QuasiCompact f] [IsIntegral X] : IsIntegral f.image :=
  isIntegral_of_schemeDominant f.toImage

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Counting_Model
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-- Closure step: it suffices to pre-immerse `X` over a
qc flat preimmersion of bases into a proper scheme. -/
lemma of_preimmersion {S T P : Scheme.{0}}
    (π : X ⟶ S) [IsIntegral X] [IsProper π]
    (u : S ⟶ T) [IsPreimmersion u] [Flat u] [QuasiCompact u]
    (q : P ⟶ T) [IsProper q]
    (f : X ⟶ P) [IsPreimmersion f] (e : f ≫ q = π ≫ u) :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (p : Z ⟶ T),
      IsProper p ∧ ∃ j, IsPullback j π p u ∧ ∃ k, j ≫ k = f := by
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  refine ⟨_, isIntegral_image f, f.imageι ≫ q, inferInstance, _,
    f.isPullback_toImage_of_lift_closed π q u e ?_, f.imageι, by simp⟩
  let g := pullback.lift f π e
  have : IsProper (g ≫ pullback.snd q u) := by
    unfold g
    rw [pullback.lift_snd]; infer_instance
  have : IsPreimmersion (g ≫ pullback.fst q u) := by
    unfold g
    rw [pullback.lift_fst]; infer_instance
  have := IsProper.of_comp g (pullback.snd q u)
  have := IsPreimmersion.of_comp g (pullback.fst q u)
  exact .of_isPreimmersion g g.isClosedMap.isClosed_range

end Model

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_Ultrapoint
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology Filter
open OAI.NumberTheory.Transcendence Spectral

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)]

structure IsUltrapoint (x : ∀ i, X.pt (F i)) (a : X.pt (Ultrafield u F)) : Prop where
  patch : Spectral.IsLimit (u.map fun i => (x i).support) a.support
  eval {s : X.Raw} (hs : X.RegAt a.support s) :
    a.eval s = Ultrafield.mk (fun i => (x i).eval s)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Comparison_Counting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage for points and counting -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

variable [NumberField k]

def model (M : CountingModel π) : ReductionModel π :=
  ⟨M.S₀, M.Y, M.model, M.proper, M.j, M.genericFibre⟩

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_HeightCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic Jacobian estimate in bounded degree

The milestone `BoundedDegreeJacobianBound` is stated in terms of function fields; this allows its
proof, using a valuation-wise limit (variant) and a tensor norm over conjugates
(as in [CV]), to be developed independently of the scheme layer.

* The values `J` are logarithmic Jacobians relative to one reference
  determinant.  At a place, choose any one among a fixed finite list of
  these logarithmic Jacobians. We bound the weighted sum of logarithms.
* For the chosen chart only, a penalty is charged if one of the coordinate
  functions is not a unit at a finite place. Regardless of how many
  coordinates are nonunits, the cost is one step `log p / e`, so the cost
  times the local weight is log norm divided by field degree.
* Evaluation on specializing `K` is expressed by `IsEval`, equivalently
  evaluation into the ultraproduct field together with choices of
  representatives. Thus any fixed finite list of nonzero elements of `K`
  eventually specializes to nonzero elements.
* The scale `H` tends to infinity. The fields are allowed to change,
  of bounded degree. The discriminant term has exactly the normalization
  of Theorem A of Main (and `logDiscr`).

This asymptotic Jacobian estimate will be used on a finite system of log
charts to give a proof of Theorem A.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

open scoped Classical in
def penalty {K : Type} [Field K] [NumberField K] {I : Type}
    (v : Place K) (f : I → K) : ℝ :=
  if ∀ i, v.abv (f i) = 1 then 0 else step v

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Limiting globally valued field of rational and algebraic sequences

For countably many algebraic sequences of height `O(h)` as `h → ∞`, we use the product formula
(at every stage) normalized by `h` as a limiting product formula on the field of sequences.
See the construction in the subsequent files of this directory.

To preserve the reduced boundary term, we also record a step size `τ` measuring the
log-price of one prime. On a subfield of rational sequences the resulting GloballyValuedField will satisfy
`LogJac` by the Jacobian estimate.
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι F K : Type} [Field F] [Field K]

namespace ArithmeticLimit

/-- Log residue characteristic; zero at archimedean places. -/
def step {L : Type} [Field L] [NumberField L] (w : Place L) : ℝ :=
  w.base.elim 0 fun p ↦ Real.log p.val

end ArithmeticLimit

open ArithmeticLimit

/-- Data guaranteed by `ArithmeticLimitTheorem`. A spot is an ultrafilter selecting places as the
stage varies; a positive scale on stage-place pairs divides their log absolute values. `τ` is
the limit of similarly divided log primes; if infinite, set it to zero. The nonnegative
density `ρ` specifies the costs the measure represents through `Controlled`, including fixed
sequences from `F`. -/
structure ArithmeticLimit (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) where
  V : Type
  [meas : MeasurableSpace V]
  G : GloballyValuedField F V
  spot : V → Ultrafilter (Σ i, Place (N i))
  proj (v) : Tendsto (fun z : Σ i, Place (N i) ↦ z.1) (spot v) u
  scl : (Σ i, Place (N i)) → ℝ
  scl_pos (z) : 0 < scl z
  τ : V → ℝ
  τ_nonneg (v) : 0 ≤ τ v
  τ_meas : Measurable τ
  τ_lim (v) :
    Tendsto (fun z ↦ step z.2 / scl z) (spot v) (𝓝 (τ v)) ∨
    τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / scl z) (spot v) atTop
  ρ : (Σ i, Place (N i)) → ℝ
  ρ_nonneg (z) : 0 ≤ ρ z
  ctrl {x X} (hX : Ultrafield.mk X = φ x) :
    Controlled u ρ (fun z ↦ Real.log (z.2.abv (X z.1)))
  val_lim (v) {x X} (hX : Ultrafield.mk X = φ x) :
    Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / scl z) (spot v) (𝓝 (Real.log (G.abs v x)))
  trivial_nat (v) (n : ℕ) (hn : n ≠ 0) : G.abs v (n : F) = 1
  integral {c} (hc : Controlled u ρ c) :
    ∃ g, Integrable g G.μ ∧ (∀ v, Tendsto (fun z ↦ c z / scl z) (spot v) (𝓝 (g v))) ∧
      Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
        (𝓝 (∫ v, g v ∂G.μ))

attribute [instance] ArithmeticLimit.meas

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Places
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimit distributions on places
-/

section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)

variable {u α}

open OAI.MeasureTheory

def Weights.stage {X : Type} [TopologicalSpace X] (w : Weights X) : WeakLimit.Stage X where
  mean :=
   { toFun := fun f ↦ ∑ᶠ x, w.val x * f x
     map_add' := fun f g ↦ by
       rw [← finsum_add_distrib (w.mul_fin f) (w.mul_fin g)]
       exact finsum_congr fun x ↦ mul_add ..
     map_smul' := fun r f ↦ by
       change (∑ᶠ x, w.val x * (r * f x)) = r * _
       rw [mul_finsum]
       exact finsum_congr fun x ↦ mul_left_comm .. }
  const c := by
    change ∑ᶠ x, w.val x * c = _
    rw [← finsum_mul, w.total, one_mul]
  good := Set.univ
  upper f := by
    let y := ∑ᶠ x, w.val x * f x
    change ∃ x ∈ Set.univ, y ≤ f x
    by_contra! h
    have : 0 < ∑ᶠ x, w.val x * (y - f x) := by
      have : ∃ x, 0 < w.val x := by
        by_contra! h'
        have := w.total
        simp_rw [show ∀ x, w.val x = 0 from fun x ↦ (h' x).antisymm (w.nn x)] at this
        simp at this
      exact finsum_pos (fun x ↦ mul_nonneg (w.nn x) (sub_nonneg.mpr (h x trivial).le))
        (this.imp fun x hx ↦ mul_pos hx (sub_pos.mpr (h x trivial))) (w.mul_fin _)
    simp only [mul_sub] at this
    rw [finsum_sub_distrib (w.mul_fin _) (w.mul_fin _), ← finsum_mul, w.total, one_mul] at this
    exact lt_irrefl y (sub_pos.mp this)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_Matrices
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h

def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl

lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩

end

/-! ## Lifting invertible matrices -/

variable {K : Type} [Field K]

def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range

open Elimination

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩

end

/-! ## Normalizing a flag representative -/

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The block of `A` at weight `k`. -/
def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val

lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl

/-- Block-determinant character, multiplicative on the Levi of weight `w`. -/
def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k

lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]

lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm

lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox

variable {ι : Type}

abbrev Matrices (n : ι → ℕ) (R : Type) := ∀ i, Mat (n i) (n i) R

abbrev GLs (n : ι → ℕ) (R : Type) [CommRing R] := ∀ i, Gn (n i) R

variable {n : ι → ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

def mats : GLs n R →* Matrices n R :=
  MonoidHom.piMap fun _ => Units.coeHom _

def permG (R : Type) [CommRing R] : Perms n →* GLs n R :=
  MonoidHom.piMap fun _ => Gn.perm R

def mapG (f : R →+* S) : GLs n R →* GLs n S :=
  MonoidHom.piMap fun _ => Gn.map f

def diagG (u : Cell n → Rˣ) : GLs n R :=
  fun i => Gn.diag (slot u i)

def trG (g : GLs n R) : GLs n R :=
  fun i => Gn.tinv ((g i)⁻¹)

def subgroups (H : ∀ i, Subgroup (Gn (n i) R)) : Subgroup (GLs n R) :=
  (Subgroup.pi Set.univ H).copy {g | ∀ i, g i ∈ H i} (by ext; simp [Subgroup.mem_pi])

section
variable {α : Type} [LinearOrder α]

def Par (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => par R (slot w i)

def Levi (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => levi R (slot w i)

end

variable [Fintype ι]

/-! ## Weights -/

/-! ## Character -/

def character (w : Cell n → ℕ) (g : GLs n R) : R :=
  ∏ i, charOne (slot w i) (g i).val

section
variable {w : Cell n → ℕ} {g : GLs n R}

lemma character_mul (hg : g ∈ Levi R w) (h : GLs n R) :
    character w (g * h) = character w g * character w h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => charOne_mul (hg i) _

lemma character_one (w : Cell n → ℕ) : character w (1 : GLs n R) = 1 := by
  simp [character, charOne_one]

end

/-! ## Group action on tensors -/

def kron (g : GLs n R) : Matrix (Tup n) (Tup n) R := piKronecker (mats g)

section

variable [DecidableEq ι]

/-- Coordinate change of basis. -/
def act (x : Tup n → R) (g : GLs n R) : Tup n → R :=
  x ᵥ* kron g

lemma act_apply (x : Tup n → R) (g : GLs n R) (k : Tup n) :
    act x g k = ∑ j, x j * kron g j k := rfl

end

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma act_coords [DecidableEq ι] (t : MultilinearMap K E K)
    (b : ∀ i, Basis (Fin (n i)) K (E i)) :
    act (coords e t) (fun i => changeMatrix (e i) (b i)) = coords b t := by
  funext k
  symm
  have h := t.map_sum (fun i j => (e i).repr (b i (k i)) j • e i j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
  rw [coords, h, act_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

/-! ## Tensor powers -/

open OAI.NumberTheory.Transcendence.TPower

section
variable {J A : Type} [CommMonoid A]

/-- Monomials (words) of length m in x, as a pure tensor. -/
def monos (m : ℕ) (x : J → A) : (Fin m → J) → A :=
  piKVec (fun _ => x)

lemma monos_apply (m : ℕ) (x : J → A) (w : Fin m → J) :
    monos m x w = ∏ l, x (w l) := rfl

lemma monos_smul (m : ℕ) (c : R) (x : J → R) :
    monos m (c • x) = c ^ m • monos m x := by
  simpa only [monos, Fintype.card_fin] using piKVec_smul_const c (fun _ : Fin m => x)

end

variable {m : ℕ}

lemma monos_wtProd {A : Type} [CommMonoid A] (d : Cell n → A) (w : Word n m) :
    monos m (wtProd d) w = ∏ a, d a ^ counts w a := by
  simp only [monos_apply, wtProd_count, counts]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

/-! ## Passing to associated graded -/

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_OptimalWeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Optimal weight

We optimize over all bases, geometrically. There are only finitely many
possible supports; we already know how to optimize in fixed coordinates.
As at a fixed support, the optimizer is essentially unique (Kempf):
using a common basis adapted to both flags, furnished by Bruhat decomposition,
we return to fixed coordinates. In particular we can descend the optimizer
to the ground field by a trace argument.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]

@[expose] def Bound (x : Tup n → K) (r : ℚ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (g : GLs n L) (w : Weight n),
    Feasible (support (act (f ∘ x) g)) w → score w ≤ r

/-- A weight maximizing `score` among all feasible weights in all bases.
The tensor `x` is written in a maximizing basis. -/
structure Optimal (x : Tup n → K) (w : Weight n) : Prop where
  ne : x ≠ 0
  feasible : Feasible (support x) w
  bound : Bound x (score w)

/-! ## Finite-extension witness -/

/-! ## Descent -/

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor invariant separates from zero

Consider the orbit of a row vector (over a characteristic zero field)
under a transpose-stable monoid of rational matrices.
Suppose no valuative degeneration of the orbit to zero exists:
consider the algebra of all functions on the monoid, over the field;
under an algebra homomorphism from it to a valued field extending
the trivially valued field, the orbit coordinates can't all map into
the maximal ideal of the valuation ring.
Then an invariant rational functional applied to some positive tensor
power of the vector is nonzero.

We first use the valuative characterization of closure, in an elementary
form. This gives a positive-degree tensor-power expression, a priori
inhomogeneous and non-invariant, that evaluates identically one on the orbit.
A variant of Reynolds averaging finishes the argument. Here is how this
latter part works:

* Work in the function space on the monoid with values in the field.
  Call a rational subspace good if shift-stable and avoiding the constant
  one.
* Consider one positive-degree term, i.e. a rational tensor coefficient
  vector evaluated on the orbit (and scaled by some fixed scalar).
  Suppose invariant tensors contribute the zero function. Then (`enlarge`)
  adjoining all those functions (varying the coefficient vector while
  fixing the degree and scalar) to any good subspace leaves a good
  subspace. Otherwise consider the vectors giving the function one modulo
  the subspace. The orthogonally distinguished point of this affine space
  is invariant: matrices act on this affine space, and by transpose
  stability also preserve orthogonality to its direction.
* This would imply any finite sum of such terms can be absorbed by a good
  subspace, impossible since one is such a sum.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix OAI.NumberTheory.Transcendence.TPower

/-! ## Valuative closure -/

variable {K R I : Type} [Field K] [CommRing R]

section

variable (K) [Algebra K R]

def positiveSpan (y : I → R) : Submodule K R :=
  Submodule.span K {r | ∃ m : ℕ, 0 < m ∧ ∃ w, monos m y w = r}

end

/-! ## Reynolds averaging -/

variable [CharZero K] {G : Type} [Monoid G]

variable [Fintype I]

def expr (y : G → I → K) (m : ℕ) (c : K) :
    ((Fin m → I) → ℚ) →ₗ[ℚ] (G → K) where
  toFun a g := c * (monos m (y g) ⬝ᵥ (Rat.castHom K ∘ a))
  map_add' a b := by
    have : Rat.castHom K ∘ (a + b) = Rat.castHom K ∘ a + Rat.castHom K ∘ b :=
      funext fun _ => map_add _ _ _
    funext
    simp only [this, Pi.add_apply, dotProduct_add, mul_add]
  map_smul' r a := by
    have : Rat.castHom K ∘ (r • a) = r • (Rat.castHom K ∘ a) :=
      funext fun _ => map_rat_smul _ _ _
    funext
    simp only [this, Pi.smul_apply, RingHom.id_apply, dotProduct_smul, mul_smul_comm]

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_LeviInvariant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

variable {K : Type} [Field K] {w : Weight n}

/-! ## Rational points of twisted Levi -/

def twists (d : ℕ) (p : Cell n → ℕ) : Submonoid (ℚ × GLs n ℚ) where
  carrier := {z | z.2 ∈ Levi ℚ p ∧ z.1 ^ d * character p z.2 = 1}
  one_mem' := ⟨(Levi ℚ p).one_mem, by simp [character_one]⟩
  mul_mem' := by
    rintro ⟨c, g⟩ ⟨b, h⟩ ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨(Levi ℚ p).mul_mem hg hh, ?_⟩
    change (c * b) ^ d * character p (g * h) = 1
    change g ∈ Levi ℚ p at hg
    rw [mul_pow, character_mul hg, mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) eg eh).trans (one_mul _)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

def Tri (g : GLs n R) : Prop := ∀ i, g i ∈ par R id

/-! ## Valuative estimates -/

/-! ## Conclusion -/

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_FieldTower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field extension lemmas on differentials

Some supplements to the characteristic-zero field theory API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h

variable {k}

variable {ι : Type*}

variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]

-- Adapted from `Transcendence.Fields.ker_dProj` for algebraMap
omit [CharZero L] in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_NormalCrossings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings

We encode reduced boundaries by closed subsets, and use "NC" for normal crossings
(including the possible self-crossings), "SNC" for *simple* normal crossings.
Over a field these are the hypotheses on the divisor in Theorem A and on
the resolutions used to define E and τ, respectively.

`AlgebraicGeometry.Scheme.Hom.SNC` specifies a strictly normal crossing family
of closed subschemes in terms of relative coordinate systems. The labels meeting
any point are each locally cut out by one coordinate (different coordinates in
one partial coordinate system), where partial coordinate systems have the smooth
lifting property; equivalently one may use subsets of full étale coordinate systems.

Thus our `SNC` means the closed set is the union of a finite such family of
coordinate divisors. `NC` means this holds étale locally.
Over a field we will prove in particular that the reduced structure of an NC
closed set is an effective Cartier divisor; we use this divisor to form
the log canonical bundle.

Both notions allow the empty boundary.
-/

section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Simple normal crossings for a closed set (`f` smooth is part of this). -/
def SNC (f : X ⟶ S) (D : Set X) : Prop :=
  ∃ (ι : Type) (I : ι → X.IdealSheafData), f.SNC I ∧ ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support

/-- (Geometric) normal crossings, i.e. SNC étale locally. -/
def NC (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
    Etale p ∧ x ∈ Set.range p ∧ SNC (p ≫ f) (p ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_ParameterProduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product-of-parameters definition of (simple) normal crossings

E.g. for comparison with [CV] §1.
-/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

open IsLocalRing

def ParameterSNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, ParameterEquation (I.stalk x)

def ParameterNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ ParameterEquation ((I.comap p).stalk y)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma SNC.nc (h : SNC f D) : NC f D := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [Category.id_comp]
  exact h

lemma SNC.isClosed (h : SNC f D) : IsClosed D := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD]
  exact isClosed_iUnion_of_finite fun _ => (I _).support.isClosed

lemma NC.isClosed (h : NC f D) : IsClosed D := by
  refine isOpen_compl_iff.mp ?_
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨p '' (p ⁻¹' D)ᶜ, ?_, p.isOpenMap _ hs.isClosed.isOpen_compl, ⟨y, hx, rfl⟩⟩
  exact Set.image_subset_iff.mpr Set.Subset.rfl

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

lemma reduced_boundaryIdeal (D : Set X) : IsReduced (boundaryIdeal D).subscheme := by
  unfold boundaryIdeal
  infer_instance

open CategoryTheory.Limits TopologicalSpace

lemma boundaryIdeal_comap (D : Set X) (p : Y ⟶ X) [Smooth p] :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := reduced_boundaryIdeal D
  have := Smooth.isReduced (((boundaryIdeal D).comapIso p).hom ≫ pullback.snd _ _)
  have e : ((boundaryIdeal D).comap p).support = ⟨closure (p ⁻¹' D), isClosed_closure⟩ := by
    ext y
    rw [support_comap]
    change y ∈ p ⁻¹' closure D ↔ y ∈ closure (p ⁻¹' D)
    rw [p.isOpenMap.preimage_closure_eq_closure_preimage p.continuous]
  rw [boundaryIdeal, ← e, vanishingIdeal_support_of_reduced]

open IsLocalRing

lemma principalCartier_of_faithfullyFlat {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R']
    {J : Ideal R} (φ : R →+* R') (hf : φ.FaithfullyFlat) (hp : PrincipalCartier (J.map φ)) :
    PrincipalCartier J := by
  obtain ⟨b, hb, e⟩ := hp
  have : ¬ J.map φ ≤ Ideal.span {b} * maximalIdeal R' := by
    rw [e, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul]
    rintro ⟨u, hu, he⟩
    exact (show ¬ IsUnit u from hu) (by
      rw [(mul_cancel_left_mem_nonZeroDivisors hb).mp (he.trans (mul_one b).symm)]
      exact isUnit_one)
  rw [Ideal.map_le_iff_le_comap] at this
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mem_map_of_mem φ ha))
  have hv : IsUnit u := by
    by_contra h
    exact ha' (Ideal.mem_span_singleton_mul.mpr ⟨u, h, hu.symm⟩)
  refine ⟨a, mem_nonZeroDivisors_of_injective hf.injective
    (hu.symm ▸ mul_mem hb hv.mem_nonZeroDivisors), ?_⟩
  let := φ.toAlgebra
  have : Module.FaithfullyFlat R R' := hf
  apply Ideal.map_injective_of_faithfullyFlat (B := R')
  rw [Ideal.map_span, Set.image_singleton]
  change J.map φ = Ideal.span {φ a}
  rw [e, hu, Ideal.span_singleton_mul_right_unit hv]

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_JacobianEnvelope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Valuation ring. -/
def localO (G : GloballyValuedField K V) (v : V) : ValuationSubring K :=
  (OAI.NumberTheory.Transcendence.Gauss.toValuation (G.abs v) (G.nonarch v)).valuationSubring

variable (k) in
/-- The cotangent unit probes for our tangent metric. A step of zero
permits arbitrary dlogs; with a positive step we use dlogs of units only. -/
def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})

variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

variable [Fintype ι]

variable [DecidableEq ι]

variable {E : IntermediateField k K}

variable [CharZero k]

variable (k) in
/-- Determinant control of every intersection lattice along an independent tuple. -/
def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TangentMetric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- `p` tests exactly against our differential lattice. -/
def IsPolar (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) (p : UltrametricSeminorm (G.abs v) (Derivation k K K)) : Prop :=
  ∀ d c, p d ≤ c ↔ ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c

/-! ## Regularity -/

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_WittDifferential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two Witt lemmas for A and DenseOpen

* Witt vectors of a subring, as a subring.
* For polynomial evaluation, the new slot at positive index j contributes
  via the differential with a Frobenius twist; the residual is what one
  gets by setting slots from j on to zero in the inputs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩

/-! ## New slot acts by differential -/

section
variable [CharP R p]

@[expose] def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)

variable {d s : ℕ} {ι κ : Type}

/-- Relative-rank bound at a single prime. -/
def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)

variable (K : Type) [Field K] [NumberField K]

variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]

/-- The associated reduction of algebraic integers to the base slot. -/
abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_HermiteMatrix
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hermite transport matrix with the shift written as a fraction

For a shift `t = x / y`, use the Hermite matrix from WJ multiplied by
`y^(m*ν)`. (As there, relative to Main we also have independent mixing
of the columns at each node.) We define our matrix formally in terms of
`x,y`, as the entries use basis polynomials which factor linearly:

  * For column `j` the WJ fundamental polynomial has a product with
    `ν` factors `X-node` at each node except the column's own node;
    there only as many factors as the column's order. Pad with factors
    `1` there.
  * For each row/column pair, shift each factor by `t + row.node` and
    multiply it by `y`. The resulting linear and constant coefficients
    are expressed as `slope` and `intercept` in `x,y`. Extracting
    one coefficient from the product gives us the matrix entry. Thus
    we have a `splitPower` per entry for which we reuse archimedean estimates.

In particular, this works over the ring of integers. And, to establish
the identity between the matrices, we only need the relation `y * t = x`
(which persists upon reduction), no actual division.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual

variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]

def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1

def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y

def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0

/-- Denominator-cleared Hermite matrix for shift with numerator `x`, denominator `y`. -/
def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm

open NumberField

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_Grid
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding on a grid

Overlay a translate of the encoding polynomial at each grid node, with
independent multiplicities. Evaluate the Taylor-matrix motion for this
sum on the shifted grid. Increasing just the `j`-th multiplicity realizes
our prescribed central translation at the `j`-th node, giving a match
(except the rare wraparound case).
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open MvPolynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport

variable {s r d m M : ℕ}

/-- A prescribed constant jet at `a`. -/
def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0

/-- Overlay translated copies of the encoding polynomial. -/
def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (- point ℤ j) f

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallGenerators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small generators

The monomials through degree `m` at a tuple of small integral elements span the field,
provided there are at least as many monomials as the degree of the field. See
`generators` (the spanning conclusion formulated as an invertible matrix of conjugates).
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ : Type*} {m : ℕ}

/-- Columns: chosen monomials. Rows: chosen points. -/
@[expose] def evalMat {R : Type*} [CommMonoid R] (idx : κ → Mon ι m)
    (z : κ → ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => monoEval (idx j).val (z i)

open NumberField

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independent Taylor coefficients

Over a field, interpolation on values implies interpolation of jets after a controlled
increase in degree. Extract monomials whose jets form a basis. Consequently, at the point
provided by `generators`, jets on suitable monomials are linearly independent over ℤ.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}

/-! ## Quotient by the jet ideal -/

/-! ## Sparse polynomials -/

section

variable [Fintype κ] (idx : κ → Mon ι m)

/-- Make a polynomial supported on chosen monomials. -/
@[expose] def sparse (x : κ → R) : MvPolynomial ι R :=
  ∑ j, monomial (idx j).val (x j)

/- Generalizing calculations on `fromCoeffs` in Transcendence.Shared.PolyAction.Coords. -/

end

/-! ## Interpolation -/

variable {idx : κ → Mon ι m}

variable {K : Type*} [Field K]

/-! ## Jet at an integral point -/

/-- Taylor expansion of an integer polynomial around `b`. -/
@[expose] def expandAt (b : ι → R) : MvPolynomial ι ℤ →+* MvPolynomial ι R :=
  (translate b).toRingHom.comp (map (Int.castRingHom R))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def _root_.ec43541_3918_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_7 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_3918_1_0

@[reducible] noncomputable def _root_.ec43541_3918_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec43541_3918_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_3918_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec43541_3918_1_8

@[reducible] noncomputable def _root_.ec43541_3918_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_3918_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_3918_1_0

@[reducible] noncomputable def _root_.ec43541_3918_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_3918_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_3918_1_14

@[reducible] noncomputable def _root_.ec43541_3918_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec43541_3918_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_3918_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_3918_1_19

@[reducible] noncomputable def _root_.ec43541_3918_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136))

@[reducible] noncomputable def _root_.ec43541_3918_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec43541_3918_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128))

@[reducible] noncomputable def _root_.ec43541_3918_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec43541_3918_1_9 ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def _root_.ec43541_3918_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440))

@[reducible] noncomputable def _root_.ec43541_3918_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5600) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5600))

@[reducible] noncomputable def _root_.ec43541_3918_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec43541_3918_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec43541_3918_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_3918_1_134

@[reducible] noncomputable def _root_.ec43541_3918_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec43541_3918_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec43541_3918_1_8 ec43541_3918_1_145 ec43541_3918_1_100

@[reducible] noncomputable def _root_.ec43541_3918_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_3918_1_22 ec43541_3918_1_190

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-! ## Boxes -/

@[reducible] noncomputable def _root_.ec43541_7572_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_1

@[reducible] noncomputable def _root_.ec43541_7572_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_7572_1_7

@[reducible] noncomputable def _root_.ec43541_7572_1_17 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) (nat_lit 1) ec43541_7572_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4028))

@[reducible] noncomputable def _root_.ec43541_7572_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec43541_7572_1_4 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec43541_7572_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_1 ec43541_7572_1_12 ec43541_7572_1_17

@[reducible] noncomputable def _root_.ec43541_7572_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4028) ec43541_7572_1_5 ec43541_7572_1_39 ec43541_7572_1_51

@[reducible] noncomputable def _root_.ec43541_7669_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_2 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_7669_1_0

@[reducible] noncomputable def _root_.ec43541_7669_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec43541_7669_1_11

@[reducible] noncomputable def _root_.ec43541_7669_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_7669_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_7669_1_0

@[reducible] noncomputable def _root_.ec43541_7669_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec43541_7669_1_5

@[reducible] noncomputable def _root_.ec43541_7669_1_46 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_7669_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_7669_1_28

@[reducible] noncomputable def _root_.ec43541_7669_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_7669_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_7669_1_47

@[reducible] noncomputable def _root_.ec43541_7669_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec43541_7669_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160))

@[reducible] noncomputable def _root_.ec43541_7669_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec43541_7669_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92))

@[reducible] noncomputable def _root_.ec43541_7669_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec43541_7669_1_2 ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec43541_7669_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def _root_.ec43541_7669_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2400) (nat_lit 1) ec43541_7669_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2400))

@[reducible] noncomputable def _root_.ec43541_7669_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec43541_7669_1_6 ec43541_7669_1_92

@[reducible] noncomputable def _root_.ec43541_7669_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec43541_7669_1_22 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec43541_7669_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec43541_7669_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec43541_7669_1_5 ec43541_7669_1_48 ec43541_7669_1_86

@[reducible] noncomputable def _root_.ec43541_7669_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec43541_7669_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec43541_7669_1_11 ec43541_7669_1_151 ec43541_7669_1_85

@[reducible] noncomputable def _root_.ec43541_7669_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) ec43541_7669_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2400) ec43541_7669_1_13 ec43541_7669_1_151 ec43541_7669_1_99

@[reducible] noncomputable def _root_.ec43541_7669_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec43541_7669_1_21 ec43541_7669_1_211

@[reducible] noncomputable def _root_.ec43541_7669_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec43541_7669_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 160) ec43541_7669_1_25 ec43541_7669_1_151 ec43541_7669_1_170

/-! ## Quotient -/

variable [Finite ι]

@[reducible] noncomputable def _root_.ec43541_9219_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_4 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_6 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9219_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_9219_1_1

@[reducible] noncomputable def _root_.ec43541_9219_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9219_1_1

@[reducible] noncomputable def _root_.ec43541_9219_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9219_1_9

@[reducible] noncomputable def _root_.ec43541_9219_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9219_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_9219_1_9

@[reducible] noncomputable def _root_.ec43541_9219_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9219_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9219_1_15

@[reducible] noncomputable def _root_.ec43541_9219_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec43541_9219_1_4 ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec43541_9219_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) ec43541_9219_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def _root_.ec43541_9219_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9219_1_1) :=
  ec43541_9219_1_6 ec43541_9219_1_22 ec43541_9219_1_34

@[reducible] noncomputable def _root_.ec43541_9919_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_4 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_9 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_22 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec43541_9919_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec43541_9919_1_11

@[reducible] noncomputable def _root_.ec43541_9919_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec43541_9919_1_11

@[reducible] noncomputable def _root_.ec43541_9919_1_24 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec43541_9919_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_9919_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9919_1_15

@[reducible] noncomputable def _root_.ec43541_9919_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_9919_1_18

@[reducible] noncomputable def _root_.ec43541_9919_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec43541_9919_1_2

@[reducible] noncomputable def _root_.ec43541_9919_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec43541_9919_1_17

@[reducible] noncomputable def _root_.ec43541_9919_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec43541_9919_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec43541_9919_1_17

@[reducible] noncomputable def _root_.ec43541_9919_1_35 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9919_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_9919_1_15

@[reducible] noncomputable def _root_.ec43541_9919_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec43541_9919_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec43541_9919_1_23

@[reducible] noncomputable def _root_.ec43541_9919_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9919_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec43541_9919_1_26

@[reducible] noncomputable def _root_.ec43541_9919_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec43541_9919_1_26

@[reducible] noncomputable def _root_.ec43541_9919_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_9919_1_30

@[reducible] noncomputable def _root_.ec43541_9919_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec43541_9919_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec43541_9919_1_33

@[reducible] noncomputable def _root_.ec43541_9919_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec43541_9919_1_42

@[reducible] noncomputable def _root_.ec43541_9919_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec43541_9919_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec43541_9919_1_51

@[reducible] noncomputable def _root_.ec43541_9919_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec43541_9919_1_0 ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec43541_9919_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec43541_9919_1_5 ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec43541_9919_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) ec43541_9919_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def _root_.ec43541_9919_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def _root_.ec43541_9919_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec43541_9919_1_9 ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def _root_.ec43541_9919_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def _root_.ec43541_9919_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def _root_.ec43541_9919_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec43541_9919_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def _root_.ec43541_9919_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_9919_1_16) :=
  ec43541_9919_1_24 ec43541_9919_1_19 ec43541_9919_1_115

@[reducible] noncomputable def _root_.ec43541_9919_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_9919_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_9919_1_18 ec43541_9919_1_42 ec43541_9919_1_119

@[reducible] noncomputable def _root_.ec43541_9919_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_9919_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec43541_9919_1_3 ec43541_9919_1_21 ec43541_9919_1_150

@[reducible] noncomputable def _root_.ec43541_9919_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec43541_9919_1_14 ec43541_9919_1_21 ec43541_9919_1_144

@[reducible] noncomputable def _root_.ec43541_9919_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec43541_9919_1_36 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec43541_9919_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec43541_9919_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec43541_9919_1_2 ec43541_9919_1_89 ec43541_9919_1_130

@[reducible] noncomputable def _root_.ec43541_9919_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec43541_9919_1_32 ec43541_9919_1_189

@[reducible] noncomputable def _root_.ec43541_9919_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_9919_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec43541_9919_1_30 ec43541_9919_1_19 ec43541_9919_1_200

@[reducible] noncomputable def _root_.ec43541_9919_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec43541_9919_1_11) :=
  ec43541_9919_1_22 ec43541_9919_1_192 ec43541_9919_1_133

@[reducible] noncomputable def _root_.ec43541_9919_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec43541_9919_1_70 ec43541_9919_1_234

@[reducible] noncomputable def _root_.ec43541_9919_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec43541_9919_1_47 ec43541_9919_1_253

@[reducible] noncomputable def _root_.ec43541_9919_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec43541_9919_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec43541_9919_1_31 ec43541_9919_1_203 ec43541_9919_1_211

@[reducible] noncomputable def _root_.ec43541_10035_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def _root_.ec43541_10035_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def _root_.ec43541_10035_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec43541_10035_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def _root_.ec43541_10035_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) ec43541_10035_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

/-! ## Finite geometric series -/

variable {κ : Type*}

variable {M : ℕ}

variable {R J : ℝ}

@[reducible] noncomputable def ec98938_5036_1_0 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) R

@[reducible] noncomputable def ec98938_5036_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec98938_5036_1_8

@[reducible] noncomputable def ec98938_5036_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_5036_1_1

@[reducible] noncomputable def ec98938_5036_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec98938_5036_1_11

@[reducible] noncomputable def ec98938_5036_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec98938_5036_1_4

@[reducible] noncomputable def ec98938_5036_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_2

@[reducible] noncomputable def ec98938_5036_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec98938_5036_1_9

@[reducible] noncomputable def ec98938_5036_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_3

@[reducible] noncomputable def ec98938_5036_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_15

@[reducible] noncomputable def ec98938_5036_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_13

@[reducible] noncomputable def ec98938_5036_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_13

@[reducible] noncomputable def ec98938_5036_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_15

@[reducible] noncomputable def ec98938_5036_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec98938_5036_1_16

@[reducible] noncomputable def ec98938_5036_1_27 :
    Nat :=
  ec98938_5036_1_23 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_28 :
    Nat :=
  ec98938_5036_1_24 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_29 :
    Nat :=
  ec98938_5036_1_20 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_5036_1_14

@[reducible] noncomputable def ec98938_5036_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_19

@[reducible] noncomputable def ec98938_5036_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_17

@[reducible] noncomputable def ec98938_5036_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec98938_5036_1_18

@[reducible] noncomputable def ec98938_5036_1_34 :
    Nat :=
  ec98938_5036_1_21 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_30

@[reducible] noncomputable def ec98938_5036_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_33

@[reducible] noncomputable def ec98938_5036_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_26

@[reducible] noncomputable def ec98938_5036_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec98938_5036_1_22

@[reducible] noncomputable def ec98938_5036_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5036_1_22

@[reducible] noncomputable def ec98938_5036_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 31) ec98938_5036_1_22

@[reducible] noncomputable def ec98938_5036_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_30

@[reducible] noncomputable def ec98938_5036_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_33

@[reducible] noncomputable def ec98938_5036_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec98938_5036_1_22

@[reducible] noncomputable def ec98938_5036_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_26

@[reducible] noncomputable def ec98938_5036_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec98938_5036_1_22

@[reducible] noncomputable def ec98938_5036_1_46 :
    Nat :=
  ec98938_5036_1_37 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_32

@[reducible] noncomputable def ec98938_5036_1_48 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_5036_1_39

@[reducible] noncomputable def ec98938_5036_1_49 :
    Nat :=
  ec98938_5036_1_36 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_50 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5036_1_29

@[reducible] noncomputable def ec98938_5036_1_51 :
    Nat :=
  ec98938_5036_1_41 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_52 :
    Nat :=
  ec98938_5036_1_35 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_53 :
    Nat :=
  ec98938_5036_1_24 ec98938_5036_1_11

@[reducible] noncomputable def ec98938_5036_1_54 :
    Nat :=
  ec98938_5036_1_21 ec98938_5036_1_8

@[reducible] noncomputable def ec98938_5036_1_55 :
    Nat :=
  Nat.mul (nat_lit 70) ec98938_5036_1_27

@[reducible] noncomputable def ec98938_5036_1_56 :
    Nat :=
  Nat.mul (nat_lit 31) ec98938_5036_1_28

@[reducible] noncomputable def ec98938_5036_1_57 :
    Nat :=
  ec98938_5036_1_20 ec98938_5036_1_11

@[reducible] noncomputable def ec98938_5036_1_58 :
    Nat :=
  ec98938_5036_1_23 ec98938_5036_1_8

@[reducible] noncomputable def ec98938_5036_1_59 :
    Nat :=
  ec98938_5036_1_44 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_60 :
    Nat :=
  ec98938_5036_1_42 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_31

@[reducible] noncomputable def ec98938_5036_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_47

@[reducible] noncomputable def ec98938_5036_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_47

@[reducible] noncomputable def ec98938_5036_1_64 :
    Nat :=
  Nat.mul (nat_lit 100) ec98938_5036_1_54

@[reducible] noncomputable def ec98938_5036_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7228))

@[reducible] noncomputable def ec98938_5036_1_66 :
    Nat :=
  ec98938_5036_1_63 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec98938_5036_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec98938_5036_1_69 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128))

@[reducible] noncomputable def ec98938_5036_1_70 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_5036_1_59

@[reducible] noncomputable def ec98938_5036_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136))

@[reducible] noncomputable def ec98938_5036_1_72 :
    Nat :=
  ec98938_5036_1_36 ec98938_5036_1_9

@[reducible] noncomputable def ec98938_5036_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec98938_5036_1_74 :
    Nat :=
  ec98938_5036_1_41 ec98938_5036_1_1

@[reducible] noncomputable def ec98938_5036_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_61

@[reducible] noncomputable def ec98938_5036_1_76 :
    Nat :=
  ec98938_5036_1_42 ec98938_5036_1_9

@[reducible] noncomputable def ec98938_5036_1_77 :
    Nat :=
  ec98938_5036_1_44 ec98938_5036_1_4

@[reducible] noncomputable def ec98938_5036_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) (nat_lit 1) ec98938_5036_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 440))

@[reducible] noncomputable def ec98938_5036_1_79 :
    Nat :=
  ec98938_5036_1_37 ec98938_5036_1_4

@[reducible] noncomputable def ec98938_5036_1_80 :
    Nat :=
  ec98938_5036_1_62 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_81 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14)) ec98938_5036_1_50

@[reducible] noncomputable def ec98938_5036_1_82 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29)) ec98938_5036_1_50

@[reducible] noncomputable def ec98938_5036_1_83 :
    Nat :=
  Nat.mul (nat_lit 4) ec98938_5036_1_76

@[reducible] noncomputable def ec98938_5036_1_84 :
    Nat :=
  ec98938_5036_1_36 ec98938_5036_1_18

@[reducible] noncomputable def ec98938_5036_1_85 :
    Nat :=
  ec98938_5036_1_63 ec98938_5036_1_2

@[reducible] noncomputable def ec98938_5036_1_86 :
    Nat :=
  ec98938_5036_1_35 ec98938_5036_1_14

@[reducible] noncomputable def ec98938_5036_1_87 :
    Nat :=
  Nat.mul (nat_lit 7) ec98938_5036_1_80

@[reducible] noncomputable def ec98938_5036_1_88 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5036_1_80

@[reducible] noncomputable def ec98938_5036_1_89 :
    Nat :=
  Nat.mul (nat_lit 4) ec98938_5036_1_66

@[reducible] noncomputable def ec98938_5036_1_90 :
    Nat :=
  ec98938_5036_1_37 ec98938_5036_1_16

@[reducible] noncomputable def ec98938_5036_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_75

@[reducible] noncomputable def ec98938_5036_1_92 :
    Nat :=
  ec98938_5036_1_62 ec98938_5036_1_2

@[reducible] noncomputable def ec98938_5036_1_93 :
    Nat :=
  ec98938_5036_1_41 ec98938_5036_1_14

@[reducible] noncomputable def ec98938_5036_1_94 :
    Nat :=
  Nat.add ec98938_5036_1_85 (nat_lit 0)

@[reducible] noncomputable def ec98938_5036_1_95 :
    Nat :=
  ec98938_5036_1_62 ec98938_5036_1_17

@[reducible] noncomputable def ec98938_5036_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_91

@[reducible] noncomputable def ec98938_5036_1_97 :
    Nat :=
  ec98938_5036_1_63 ec98938_5036_1_17

@[reducible] noncomputable def ec98938_5036_1_98 :
    Nat :=
  ec98938_5036_1_5 ec98938_5036_1_88

@[reducible] noncomputable def ec98938_5036_1_99 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_5036_1_95

@[reducible] noncomputable def ec98938_5036_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_96

@[reducible] noncomputable def ec98938_5036_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec98938_5036_1_9) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec98938_5036_1_9 R ec98938_5036_1_73

@[reducible] noncomputable def ec98938_5036_1_102 :
    Nat :=
  Nat.mul (nat_lit 10) ec98938_5036_1_97

@[reducible] noncomputable def ec98938_5036_1_103 :
    Nat :=
  ec98938_5036_1_62 ec98938_5036_1_32

@[reducible] noncomputable def ec98938_5036_1_104 :
    Nat :=
  ec98938_5036_1_7 ec98938_5036_1_94

@[reducible] noncomputable def ec98938_5036_1_106 :
    Nat :=
  Nat.add ec98938_5036_1_56 ec98938_5036_1_57

@[reducible] noncomputable def ec98938_5036_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_100

@[reducible] noncomputable def ec98938_5036_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5036_1_108

@[reducible] noncomputable def ec98938_5036_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5036_1_108

@[reducible] noncomputable def ec98938_5036_1_111 :
    Nat → Nat :=
  Nat.add ec98938_5036_1_106

@[reducible] noncomputable def ec98938_5036_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5036_1_107

@[reducible] noncomputable def ec98938_5036_1_113 :
    Nat :=
  ec98938_5036_1_109 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_114 :
    Nat :=
  Nat.add ec98938_5036_1_60 ec98938_5036_1_72

@[reducible] noncomputable def ec98938_5036_1_115 :
    Nat :=
  ec98938_5036_1_110 (nat_lit 1)

@[reducible] noncomputable def ec98938_5036_1_116 :
    Nat :=
  Nat.add ec98938_5036_1_46 ec98938_5036_1_90

@[reducible] noncomputable def ec98938_5036_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98938_5036_1_112

@[reducible] noncomputable def ec98938_5036_1_118 :
    Nat :=
  Nat.mul (nat_lit 69) ec98938_5036_1_113

@[reducible] noncomputable def ec98938_5036_1_119 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_3

@[reducible] noncomputable def ec98938_5036_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec98938_5036_1_112

@[reducible] noncomputable def ec98938_5036_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec98938_5036_1_112

@[reducible] noncomputable def ec98938_5036_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5036_1_112

@[reducible] noncomputable def ec98938_5036_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec98938_5036_1_112

@[reducible] noncomputable def ec98938_5036_1_124 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_3

@[reducible] noncomputable def ec98938_5036_1_125 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5036_1_115

@[reducible] noncomputable def ec98938_5036_1_126 :
    Nat :=
  Nat.add ec98938_5036_1_52 ec98938_5036_1_86

@[reducible] noncomputable def ec98938_5036_1_127 :
    Nat :=
  Nat.add ec98938_5036_1_70 ec98938_5036_1_79

@[reducible] noncomputable def ec98938_5036_1_128 :
    Nat :=
  Nat.add ec98938_5036_1_51 ec98938_5036_1_86

@[reducible] noncomputable def ec98938_5036_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_3 ec98938_5036_1_39 ec98938_5036_1_65

@[reducible] noncomputable def ec98938_5036_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec98938_5036_1_2 ec98938_5036_1_39 ec98938_5036_1_78

@[reducible] noncomputable def ec98938_5036_1_131 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec98938_5036_1_114

@[reducible] noncomputable def ec98938_5036_1_132 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_19

@[reducible] noncomputable def ec98938_5036_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5036_1_124

@[reducible] noncomputable def ec98938_5036_1_134 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_19

@[reducible] noncomputable def ec98938_5036_1_135 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 206)) ec98938_5036_1_125

@[reducible] noncomputable def ec98938_5036_1_136 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_31

@[reducible] noncomputable def ec98938_5036_1_137 :
    Nat :=
  Nat.add ec98938_5036_1_83 ec98938_5036_1_84

@[reducible] noncomputable def ec98938_5036_1_139 :
    Nat :=
  Nat.mul (nat_lit 100) ec98938_5036_1_132

@[reducible] noncomputable def ec98938_5036_1_140 :
    Nat :=
  Nat.mul (nat_lit 1) ec98938_5036_1_132

@[reducible] noncomputable def ec98938_5036_1_141 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_31

@[reducible] noncomputable def ec98938_5036_1_142 :
    Nat :=
  Nat.mul (nat_lit 4) ec98938_5036_1_134

@[reducible] noncomputable def ec98938_5036_1_147 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_133

@[reducible] noncomputable def ec98938_5036_1_150 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_61

@[reducible] noncomputable def ec98938_5036_1_151 :
    Nat :=
  Nat.mul (nat_lit 4) ec98938_5036_1_136

@[reducible] noncomputable def ec98938_5036_1_152 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_61

@[reducible] noncomputable def ec98938_5036_1_153 :
    Nat :=
  Nat.mul (nat_lit 2) ec98938_5036_1_141

@[reducible] noncomputable def ec98938_5036_1_154 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5036_1_146 R)

@[reducible] noncomputable def ec98938_5036_1_155 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5036_1_145 R)

@[reducible] noncomputable def ec98938_5036_1_156 :
    Nat :=
  Nat.add ec98938_5036_1_89 ec98938_5036_1_103

@[reducible] noncomputable def ec98938_5036_1_157 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_75

@[reducible] noncomputable def ec98938_5036_1_158 :
    Nat :=
  Nat.add ec98938_5036_1_102 ec98938_5036_1_87

@[reducible] noncomputable def ec98938_5036_1_159 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_75

@[reducible] noncomputable def ec98938_5036_1_160 :
    Real :=
  ec98938_5036_1_48 ec98938_5036_1_122

@[reducible] noncomputable def ec98938_5036_1_161 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_91

@[reducible] noncomputable def ec98938_5036_1_162 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_91

@[reducible] noncomputable def ec98938_5036_1_163 :
    Nat :=
  ec98938_5036_1_7 ec98938_5036_1_156

@[reducible] noncomputable def ec98938_5036_1_164 :
    Nat :=
  ec98938_5036_1_5 ec98938_5036_1_158

@[reducible] noncomputable def ec98938_5036_1_166 :
    Nat :=
  Nat.add ec98938_5036_1_74 ec98938_5036_1_126

@[reducible] noncomputable def ec98938_5036_1_167 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_96

@[reducible] noncomputable def ec98938_5036_1_168 :
    Nat :=
  Nat.add ec98938_5036_1_77 ec98938_5036_1_116

@[reducible] noncomputable def ec98938_5036_1_169 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_5036_1_22 (ec98938_5036_1_146 R)

@[reducible] noncomputable def ec98938_5036_1_170 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_96

@[reducible] noncomputable def ec98938_5036_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec98938_5036_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec98938_5036_1_8 ec98938_5036_1_112 ec98938_5036_1_68

@[reducible] noncomputable def ec98938_5036_1_172 :
    Nat :=
  ec98938_5036_1_109 ec98938_5036_1_100

@[reducible] noncomputable def ec98938_5036_1_173 :
    Nat :=
  ec98938_5036_1_110 ec98938_5036_1_100

@[reducible] noncomputable def ec98938_5036_1_175 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5036_1_174 R)

@[reducible] noncomputable def ec98938_5036_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec98938_5036_1_13 ec98938_5036_1_171

@[reducible] noncomputable def ec98938_5036_1_180 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec98938_5036_1_11) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec98938_5036_1_11 (ec98938_5036_1_146 R) ec98938_5036_1_69

@[reducible] noncomputable def ec98938_5036_1_183 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec98938_5036_1_18) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec98938_5036_1_18 (ec98938_5036_1_138 R) (ec98938_5036_1_101 R)

@[reducible] noncomputable def ec98938_5036_1_184 :
    Nat :=
  Nat.add ec98938_5036_1_118 ec98938_5036_1_139

@[reducible] noncomputable def ec98938_5036_1_187 :
    Nat :=
  Nat.add ec98938_5036_1_163 ec98938_5036_1_98

@[reducible] noncomputable def ec98938_5036_1_188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec98938_5036_1_15 (ec98938_5036_1_180 R)

@[reducible] noncomputable def ec98938_5036_1_190 :
    Nat :=
  Nat.add ec98938_5036_1_119 ec98938_5036_1_142

@[reducible] noncomputable def ec98938_5036_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_19 ec98938_5036_1_112 ec98938_5036_1_129

@[reducible] noncomputable def ec98938_5036_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec98938_5036_1_17 ec98938_5036_1_112 ec98938_5036_1_130

@[reducible] noncomputable def ec98938_5036_1_194 :
    Nat :=
  Nat.add ec98938_5036_1_104 ec98938_5036_1_164

@[reducible] noncomputable def ec98938_5036_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec98938_5036_1_184

@[reducible] noncomputable def ec98938_5036_1_196 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec98938_5036_1_4) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec98938_5036_1_4 (ec98938_5036_1_174 R) ec98938_5036_1_71

@[reducible] noncomputable def ec98938_5036_1_197 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_5036_1_1) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec98938_5036_1_1 (ec98938_5036_1_174 R) ec98938_5036_1_67

@[reducible] noncomputable def ec98938_5036_1_202 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec98938_5036_1_33 (ec98938_5036_1_183 R)

@[reducible] noncomputable def ec98938_5036_1_204 :
    Nat :=
  Nat.add ec98938_5036_1_157 ec98938_5036_1_150

@[reducible] noncomputable def ec98938_5036_1_205 :
    Nat :=
  Nat.add ec98938_5036_1_151 ec98938_5036_1_159

@[reducible] noncomputable def ec98938_5036_1_206 :
    Nat :=
  Nat.add ec98938_5036_1_162 ec98938_5036_1_140

@[reducible] noncomputable def ec98938_5036_1_208 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_31) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_31 R ec98938_5036_1_191

@[reducible] noncomputable def ec98938_5036_1_209 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_204

@[reducible] noncomputable def ec98938_5036_1_210 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_205

@[reducible] noncomputable def ec98938_5036_1_211 :
    Nat :=
  Nat.add ec98938_5036_1_167 ec98938_5036_1_153

@[reducible] noncomputable def ec98938_5036_1_212 :
    Nat :=
  Nat.add ec98938_5036_1_152 ec98938_5036_1_173

@[reducible] noncomputable def ec98938_5036_1_213 :
    Nat :=
  ec98938_5036_1_10 ec98938_5036_1_211

@[reducible] noncomputable def ec98938_5036_1_214 :
    Nat :=
  Nat.add ec98938_5036_1_161 ec98938_5036_1_170

@[reducible] noncomputable def ec98938_5036_1_215 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_212

@[reducible] noncomputable def ec98938_5036_1_217 :
    Nat :=
  ec98938_5036_1_10 ec98938_5036_1_214

@[reducible] noncomputable def ec98938_5036_1_218 :
    Nat :=
  Nat.add ec98938_5036_1_190 ec98938_5036_1_162

@[reducible] noncomputable def ec98938_5036_1_219 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_218

@[reducible] noncomputable def ec98938_5036_1_220 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_5036_1_14) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec98938_5036_1_14 (ec98938_5036_1_146 R) (ec98938_5036_1_197 R)

@[reducible] noncomputable def ec98938_5036_1_221 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec98938_5036_1_16) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136) ec98938_5036_1_16 (ec98938_5036_1_146 R) (ec98938_5036_1_196 R)

@[reducible] noncomputable def ec98938_5036_1_222 :
    Nat :=
  Nat.add ec98938_5036_1_172 ec98938_5036_1_206

@[reducible] noncomputable def ec98938_5036_1_227 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136) ec98938_5036_1_26 (ec98938_5036_1_221 R)

@[reducible] noncomputable def ec98938_5036_1_231 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_5036_1_30 (ec98938_5036_1_220 R)

@[reducible] noncomputable def ec98938_5036_1_233 :
    Nat :=
  ec98938_5036_1_6 ec98938_5036_1_222

@[reducible] noncomputable def ec98938_5036_1_234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_61) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_61 (ec98938_5036_1_155 R) (ec98938_5036_1_208 R)

@[reducible] noncomputable def ec98938_5036_1_235 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec98938_5036_1_32) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 440) ec98938_5036_1_32 (ec98938_5036_1_175 R) ec98938_5036_1_193

@[reducible] noncomputable def ec98938_5036_1_238 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 440) ec98938_5036_1_47 (ec98938_5036_1_235 R)

@[reducible] noncomputable def ec98938_5036_1_246 :
    Nat :=
  Nat.add ec98938_5036_1_195 ec98938_5036_1_209

@[reducible] noncomputable def ec98938_5036_1_248 :
    Nat :=
  Nat.add ec98938_5036_1_233 ec98938_5036_1_135

@[reducible] noncomputable def ec98938_5036_1_249 :
    Nat :=
  Nat.add ec98938_5036_1_210 ec98938_5036_1_217

@[reducible] noncomputable def ec98938_5036_1_250 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_75) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_75 (ec98938_5036_1_138 R) (ec98938_5036_1_234 R)

@[reducible] noncomputable def ec98938_5036_1_253 :
    Nat :=
  Nat.add ec98938_5036_1_147 ec98938_5036_1_246

@[reducible] noncomputable def ec98938_5036_1_254 :
    Nat :=
  Nat.add ec98938_5036_1_215 ec98938_5036_1_219

@[reducible] noncomputable def ec98938_5036_1_256 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_91) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_91 (ec98938_5036_1_154 R) (ec98938_5036_1_250 R)

@[reducible] noncomputable def ec98938_5036_1_258 :
    Nat :=
  Nat.add ec98938_5036_1_213 ec98938_5036_1_254

@[reducible] noncomputable def ec98938_5036_1_259 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_96) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_96 (ec98938_5036_1_143 R) (ec98938_5036_1_256 R)

@[reducible] noncomputable def ec98938_5036_1_261 :
    Nat :=
  Nat.add ec98938_5036_1_248 ec98938_5036_1_253

@[reducible] noncomputable def ec98938_5036_1_265 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7228) ec98938_5036_1_100) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7228) ec98938_5036_1_100 (ec98938_5036_1_175 R) (ec98938_5036_1_259 R)

@[reducible] noncomputable def ec98938_5036_1_268 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7228) ec98938_5036_1_108 (ec98938_5036_1_265 R)

@[reducible] noncomputable def ec98938_5036_1_282 :
    Nat :=
  Nat.add ec98938_5036_1_249 ec98938_5036_1_258

@[reducible] noncomputable def ec98938_5534_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_6 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R

@[reducible] noncomputable def ec98938_5534_1_7 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_10 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) R

@[reducible] noncomputable def ec98938_5534_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_0

@[reducible] noncomputable def ec98938_5534_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_5534_1_2

@[reducible] noncomputable def ec98938_5534_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_5

@[reducible] noncomputable def ec98938_5534_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_5534_1_3

@[reducible] noncomputable def ec98938_5534_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_5534_1_0

@[reducible] noncomputable def ec98938_5534_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_22

@[reducible] noncomputable def ec98938_5534_1_25 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_12 s)

@[reducible] noncomputable def ec98938_5534_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_22

@[reducible] noncomputable def ec98938_5534_1_31 :
    Nat :=
  ec98938_5534_1_27 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_32 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_5534_1_16

@[reducible] noncomputable def ec98938_5534_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_21

@[reducible] noncomputable def ec98938_5534_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_16

@[reducible] noncomputable def ec98938_5534_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_5534_1_18

@[reducible] noncomputable def ec98938_5534_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_35

@[reducible] noncomputable def ec98938_5534_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_37

@[reducible] noncomputable def ec98938_5534_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_37

@[reducible] noncomputable def ec98938_5534_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_35

@[reducible] noncomputable def ec98938_5534_1_53 :
    Nat :=
  ec98938_5534_1_27 ec98938_5534_1_3

@[reducible] noncomputable def ec98938_5534_1_55 :
    Nat :=
  ec98938_5534_1_24 ec98938_5534_1_3

@[reducible] noncomputable def ec98938_5534_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_5534_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_5534_1_35

@[reducible] noncomputable def ec98938_5534_1_58 :
    Nat :=
  ec98938_5534_1_40 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_59 :
    Nat :=
  ec98938_5534_1_46 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_33

@[reducible] noncomputable def ec98938_5534_1_61 :
    Nat :=
  ec98938_5534_1_45 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec98938_5534_1_67 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s : Nat) ↦ ec98938_5534_1_7 (ec98938_5534_1_25 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec98938_5534_1_68 :
    Nat :=
  ec98938_5534_1_40 ec98938_5534_1_0

@[reducible] noncomputable def ec98938_5534_1_69 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) (nat_lit 1) ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117242624))

@[reducible] noncomputable def ec98938_5534_1_71 :
    Nat :=
  ec98938_5534_1_46 ec98938_5534_1_0

@[reducible] noncomputable def ec98938_5534_1_72 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_59

@[reducible] noncomputable def ec98938_5534_1_73 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_5534_1_55

@[reducible] noncomputable def ec98938_5534_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_60

@[reducible] noncomputable def ec98938_5534_1_75 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_53

@[reducible] noncomputable def ec98938_5534_1_76 :
    Nat :=
  ec98938_5534_1_42 ec98938_5534_1_2

@[reducible] noncomputable def ec98938_5534_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec98938_5534_1_7 ec98938_5534_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec98938_5534_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_74

@[reducible] noncomputable def ec98938_5534_1_83 :
    Nat :=
  ec98938_5534_1_46 ec98938_5534_1_16

@[reducible] noncomputable def ec98938_5534_1_85 :
    Nat :=
  ec98938_5534_1_40 ec98938_5534_1_16

@[reducible] noncomputable def ec98938_5534_1_86 :
    Nat :=
  ec98938_5534_1_45 ec98938_5534_1_18

@[reducible] noncomputable def ec98938_5534_1_87 :
    Nat :=
  ec98938_5534_1_42 ec98938_5534_1_18

@[reducible] noncomputable def ec98938_5534_1_88 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_81 s R)

@[reducible] noncomputable def ec98938_5534_1_89 :
    Nat :=
  ec98938_5534_1_11 ec98938_5534_1_75

@[reducible] noncomputable def ec98938_5534_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_82

@[reducible] noncomputable def ec98938_5534_1_95 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_5534_1_86

@[reducible] noncomputable def ec98938_5534_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_93

@[reducible] noncomputable def ec98938_5534_1_99 :
    Nat :=
  Nat.add ec98938_5534_1_73 ec98938_5534_1_31

@[reducible] noncomputable def ec98938_5534_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_96

@[reducible] noncomputable def ec98938_5534_1_103 :
    Nat :=
  Nat.add ec98938_5534_1_68 ec98938_5534_1_58

@[reducible] noncomputable def ec98938_5534_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_102

@[reducible] noncomputable def ec98938_5534_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec98938_5534_1_98

@[reducible] noncomputable def ec98938_5534_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_104

@[reducible] noncomputable def ec98938_5534_1_107 :
    Nat :=
  Nat.add ec98938_5534_1_85 ec98938_5534_1_58

@[reducible] noncomputable def ec98938_5534_1_108 :
    Nat :=
  Nat.add ec98938_5534_1_61 ec98938_5534_1_87

@[reducible] noncomputable def ec98938_5534_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_0) :=
  ec98938_5534_1_23 ec98938_5534_1_43 ec98938_5534_1_77

@[reducible] noncomputable def ec98938_5534_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_5 ec98938_5534_1_38 ec98938_5534_1_69

@[reducible] noncomputable def ec98938_5534_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_106

@[reducible] noncomputable def ec98938_5534_1_113 :
    Nat :=
  ec98938_5534_1_11 ec98938_5534_1_108

@[reducible] noncomputable def ec98938_5534_1_114 :
    Nat :=
  Nat.add ec98938_5534_1_95 ec98938_5534_1_76

@[reducible] noncomputable def ec98938_5534_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_111

@[reducible] noncomputable def ec98938_5534_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_115

@[reducible] noncomputable def ec98938_5534_1_121 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_118 R)

@[reducible] noncomputable def ec98938_5534_1_123 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_0) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_23 (ec98938_5534_1_88 s R) (ec98938_5534_1_67 s)

@[reducible] noncomputable def ec98938_5534_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_120

@[reducible] noncomputable def ec98938_5534_1_126 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_122 s)

@[reducible] noncomputable def ec98938_5534_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_125

@[reducible] noncomputable def ec98938_5534_1_130 :
    Nat :=
  Nat.add ec98938_5534_1_89 ec98938_5534_1_99

@[reducible] noncomputable def ec98938_5534_1_131 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) (nat_lit 1) (ec98938_5534_1_122 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132))

@[reducible] noncomputable def ec98938_5534_1_132 :
    Nat :=
  Nat.add ec98938_5534_1_107 ec98938_5534_1_71

@[reducible] noncomputable def ec98938_5534_1_133 :
    Nat :=
  Nat.add ec98938_5534_1_103 ec98938_5534_1_83

@[reducible] noncomputable def ec98938_5534_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110

@[reducible] noncomputable def ec98938_5534_1_137 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_16) :=
  fun (s : Nat) ↦ ec98938_5534_1_32 (ec98938_5534_1_12 s) ec98938_5534_1_109

@[reducible] noncomputable def ec98938_5534_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_128

@[reducible] noncomputable def ec98938_5534_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_138

@[reducible] noncomputable def ec98938_5534_1_144 :
    Real → Real → Real :=
  fun (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_139 R J)

@[reducible] noncomputable def ec98938_5534_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_141

@[reducible] noncomputable def ec98938_5534_1_148 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_143 s R)

@[reducible] noncomputable def ec98938_5534_1_149 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_5534_1_16) :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_32 (ec98938_5534_1_6 R) (ec98938_5534_1_123 s R)

@[reducible] noncomputable def ec98938_5534_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_146

@[reducible] noncomputable def ec98938_5534_1_151 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_70 s (ec98938_5534_1_121 R)

@[reducible] noncomputable def ec98938_5534_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_150

@[reducible] noncomputable def ec98938_5534_1_155 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_152 s R)

@[reducible] noncomputable def ec98938_5534_1_156 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec98938_5534_1_56 (ec98938_5534_1_137 s)

@[reducible] noncomputable def ec98938_5534_1_160 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_5534_1_3) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec98938_5534_1_3 (ec98938_5534_1_12 s) (ec98938_5534_1_131 s)

@[reducible] noncomputable def ec98938_5534_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_154

@[reducible] noncomputable def ec98938_5534_1_164 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_5534_1_2) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec98938_5534_1_2 (ec98938_5534_1_122 s) ec98938_5534_1_65

@[reducible] noncomputable def ec98938_5534_1_167 :
    Nat :=
  Nat.add ec98938_5534_1_72 ec98938_5534_1_132

@[reducible] noncomputable def ec98938_5534_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_163

@[reducible] noncomputable def ec98938_5534_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169

@[reducible] noncomputable def ec98938_5534_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169

@[reducible] noncomputable def ec98938_5534_1_176 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_166 s R J)

@[reducible] noncomputable def ec98938_5534_1_178 :
    Nat :=
  ec98938_5534_1_172 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_179 :
    Nat :=
  ec98938_5534_1_171 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_180 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_56 (ec98938_5534_1_149 s R)

@[reducible] noncomputable def ec98938_5534_1_183 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec98938_5534_1_178

@[reducible] noncomputable def ec98938_5534_1_186 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_5

@[reducible] noncomputable def ec98938_5534_1_188 :
    Nat :=
  Nat.mul (nat_lit 69) ec98938_5534_1_179

@[reducible] noncomputable def ec98938_5534_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_178

@[reducible] noncomputable def ec98938_5534_1_192 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_5

@[reducible] noncomputable def ec98938_5534_1_193 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_5534_1_22 (ec98938_5534_1_160 s)

@[reducible] noncomputable def ec98938_5534_1_196 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_186

@[reducible] noncomputable def ec98938_5534_1_197 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_21

@[reducible] noncomputable def ec98938_5534_1_198 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_21

@[reducible] noncomputable def ec98938_5534_1_199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4407135)) ec98938_5534_1_189

@[reducible] noncomputable def ec98938_5534_1_200 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_33

@[reducible] noncomputable def ec98938_5534_1_201 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_5534_1_197

@[reducible] noncomputable def ec98938_5534_1_202 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_33

@[reducible] noncomputable def ec98938_5534_1_204 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_33) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135

@[reducible] noncomputable def ec98938_5534_1_205 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_196

@[reducible] noncomputable def ec98938_5534_1_206 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_5534_1_18) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec98938_5534_1_18 (ec98938_5534_1_12 s) (ec98938_5534_1_164 s)

@[reducible] noncomputable def ec98938_5534_1_207 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_60

@[reducible] noncomputable def ec98938_5534_1_208 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_60

@[reducible] noncomputable def ec98938_5534_1_209 :
    Nat :=
  Nat.mul (nat_lit 4) ec98938_5534_1_200

@[reducible] noncomputable def ec98938_5534_1_210 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_5534_1_202

@[reducible] noncomputable def ec98938_5534_1_211 :
    Nat :=
  Nat.mul (nat_lit 100) ec98938_5534_1_207

@[reducible] noncomputable def ec98938_5534_1_212 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_74

@[reducible] noncomputable def ec98938_5534_1_213 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_74

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ExceptionalPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter MvPolynomial NumberField OAI.NumberTheory.ABC.Witt

namespace Descent

variable {ι α : Type}

/-! ### Linear algebra -/

/-! ### Trace detection -/

/-! ### The exceptional polynomial -/

/-! ### Common field and supply of reductions -/

/-! ### Simultaneous avoidance -/

variable (good : (p : ℕ) → [Fact p.Prime] → MvPolynomial α (ZMod p) → Prop)

/-- Off a single rational exception we can ensure avoidance of good
mod-`p` equations for a list, simultaneously, by choosing embeddings
for the fields in the list into a common number field. -/
@[expose] def Works (s : ℕ) [NeZero s] (Q : MvPolynomial α ℚ) : Prop :=
  ∀ (J : Type) [Finite J] (L : J → Type) [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    (x : (j : J) → α → 𝓞 (L j)),
    (∀ j, aeval (fun a => (x j a).val) Q ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : (j : J) → L j →+* K),
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
        ∃ P, good p P ∧
          ∀ j, eval (W.base ∘ red ∘ RingOfIntegers.mapRingHom (f j) ∘ x j) P ≠ 0

end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Transport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

/-- Difference of block indices. -/
def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Curves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal mask curves

Changing coefficient ring, translating the parameter, and acting on
the left by a constant mask all preserve horizontality.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

namespace Shape

variable (S : Shape d s)

@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega

end Shape

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Degree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree bound in JetCount

See `JetCount.WittPolynomial` for explanation.
This grows extremely fast; not intended for actual evaluation.
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Zero

/-- The exceptional degree bound. -/
def exceptionalDegree (n b E : ℕ) :=
  (rise n)^[number n b E] (unitScale n E (number n b E))

attribute [irreducible] exceptionalDegree

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_SharedFactors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

/-- Pullback to a frame by its matrix. -/
def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx

/-- Degree and simultaneous divisibility. Use patterns `r` with `0 ≤ r j ≤ E`.
We count the powers of a shared factor's base, allowing also a perturbation
charged `E+s` times slot weight. Thus truncating in perturbation slots through
weight `ρ D` we retain at least
`((|r|-1)/n - |r|/E) * D` powers: `eq:witt-order`. -/
structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

/-- Avoiding `P` suffices for targeting nonvanishing,
at all scales divisible by the prescribed `T₀`. -/
def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0

/-- Version of `lem:witt`. -/
def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Divisibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]

variable [DecidableEq α]

variable (p) in
/-- Share substitution, using the ith coordinate as the shared factor
and leaving multipliers in all the other coordinates. -/
@[expose] def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)

/-! ## Formal variables for the substitutions -/

open Var

/-! ## Freeing the multiplier -/

open OAI.NumberTheory.ABC.Vanishing

/-! ## Perturbation -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Exponents
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {α : Type} [Fintype α] {p m B : ℕ}

section

/-- Weight for shifted energy. -/
@[expose] def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_SimultaneousTests
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting simultaneous tests

Use grid concentration and count bad coefficient positions, including
base powers. Then solve a homogeneous linear system, as in `ABC.Count.auxBound`.

Unlike in the two-variable abc library, multiplicity parameters are
bounded, so output degrees fit in a fixed multiple of input degree.
This simplifies both the monomial overcount and concentration: we
simply count *all* positions where the positive-slot monomial is
atypical.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}

/-- Uniform control of positive-slot contribution in each row. -/
@[expose] def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m+1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Substitution
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Energy using the superadditive-allowance Witt extension of a
filtration from Vojta; degree/order via `WDeg`/`WLow` as in ABC.Count.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}

section
variable [CharP R p]

def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_InitialPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An initial nonzero Witt polynomial

Regularity of both frame pullback and share substitution implies
divisibility with all patterns. Use counting to impose these tests.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}

variable [DecidableEq α] [Fact p.Prime]

variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}

def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residuals after shared factors

See “A common jet for all bases” in the main paper. In one frame write
`f` for the auxiliary Witt polynomial in those coordinates. At Witt
arguments comprising products of powers of shared factors (with small
discrepancies), it admits representatives with large powers of their base
slots and controlled residual degrees/energies.

We divide *before* substituting digit polynomials, so need neither
coprimality nor lower degree bounds on them. This file does that step in
one frame, given hypotheses on the auxiliary polynomial.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]

/- `m e j` is the multiplicity for factor label `e` in coordinate `j`. -/
variable {m : τ → α → ℕ}

/-! ## Formal expansion -/

variable [NeZero s]

/-! ## Cost in degree and energy -/

variable {f : WP α s R} {r : ℝ} {b : τ → ℕ}

/-! ## Prescribed powers -/

/-- Hypothesis for producing powers at one factor: after substituting
multiplicities of that factor (plus discrepancies), there is order at
least `d` if base slot of the factor has order one and discrepancies are
charged at rate `pen` in slot weights. -/
@[expose] def Detects (p : ℕ) [Fact p.Prime] (f : WP α s R)
    (μ : α → ℕ) (pen d : ℝ) : Prop :=
  ∀ {ι : Type} (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial ι R))
    (Y Δ : α → W p s (MvPolynomial ι R)),
    Low w 1 (W.base G) → (∀ j, WLow w pen (Δ j)) →
    Low w d (waeval (fun j => G ^ μ j * Y j + Δ j) f)

/-! ## Specialize -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Format
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

variable [Fintype α]

/-- Probe row index. -/
abbrev Row (T J : ℕ) : Type := Σ b : β, Mon σ (F.L T J b)

variable [DecidableEq β] {R : Type*} [CommRing R]

/-- Probe. -/
def S (T J : ℕ) (z : σ → R) (b : β) :
    Matrix (F.Row T J) (Mon σ J) R :=
  .of fun i m =>
    if i.1 = b then coeff m.val (translate z
      (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
    else 0

end ProbePlan

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LocalRadical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Local radical term, in Place/step conventions. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith Classical in
def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Construction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finding a plan

Common integer polynomials for digit recovery depending only on
lengths. `Factored.m` gives the budget to determine lengths. We
slightly pad the amount per digit to absorb rounding in the total
degree budget.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}

variable {r : τ → γ → ℕ}

def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := degree ..

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_SizeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open Real Filter OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational.Probes

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Fintype β] [Fintype σ]

/-- Polynomial growth and aspect ratio bound. -/
structure Dimensions (T J growth : ℕ) (ratio : ℝ) : Prop where
  row : card (F.Row T J) ≤ T ^ growth
  col : card (Mon σ J) ≤ T ^ growth
  aspect : log (card (F.Row T J)) ≤ ratio + log (card (Mon σ J))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_JacobianInequalities
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobian inequalities at high points

Two milestones. The proofs use `RationalJac` as input to `RelativeJac`,
and the latter for both A and B. Compare Main lines 3139 (Jacobian
estimates on affine space) and 3920 (the passage through tuples).

We present open-subset bounds via asymptotic evaluations of the
function field at sequences of points. A fixed list of logarithmic
Jacobian charts is evaluated and, at each place separately, one such
chart picked. If its tuple is all units there the charge is zero;
otherwise a *single* prime step (zero at infinity). Weights/finsums
and heights are as in the previous bounded-degree Jacobian argument.

`Cheap` describes a scale large enough to absorb any multiple
depending on the choice of rate. For the application the rates may
themselves vary; this is important for extracting a single exceptional
locus independent of rate.

`RelativeJac`: evaluations in extensions E of bounded degree over
the base fields F (unbounded degrees). Includes a cost of relative
ramification. `NF.IsEval` says we have a ring map into the ultraproduct.

`RationalJac`: only rational targets (purely transcendental function
field), evaluating in the base fields. Here there is no relative
ramification term. We specify a ring hom rather than `NF.IsEval`
for convenience.
-/

section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Filter Module OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded

def RelativeJacobianBound : Prop :=
  ∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, E i} (_heval : ArithmeticJacobian.IsEval u eval)
    (_hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (E i) → A,
    (∑ᶠ v : Place (E i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        ArithmeticJacobian.penalty v (fun j => eval (f (sel v) j) i))) ≤
      charge (F i) (E i) + ε * H i

def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Truncated_OpenBound
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Open form of the upper bound

Given equipped frame atlas, apply the relative arithmetic Jacobian
theorem on a generic ultrafilter of points. Compare Main 4765ff
and its subspace result at full rank; here the subspace refinement is
not needed and we essentially follow the bounded-degree formalization
with the new Jacobian input.

We are still evaluating at a field E of bounded degree over F.
-/

section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

namespace OAI.NumberTheory.Vojta.Unbounded.Truncated

variable {k : Type}
  [Field k]
  [NumberField k]
  {X : Scheme.{0}}
  [IsIntegral X]
  {π : X ⟶ Sp k}
  {D : Set X}

open TopologicalSpace

/-- Conclusion in open form for evaluation fields of bounded relative degree. -/
@[expose] def Bound (M : ReductionModel π) (D : Set X) (hL hA : X → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U : X.Opens, genericPoint X ∈ U ∧ (U : Set X) ⊆ Dᶜ ∧
    ∀ u : ℝ, 0 < u → ∃ c : ℝ,
    ∀ (F : Type) [Field F] [NumberField F]
      {E : Type} [Field E] [NumberField E] [Algebra F E] (y : X.pt E),
      y.support ∈ U → Module.finrank F E ≤ r →
      hL y.support ≤ charge F E + M.count D y + ε * hA y.support + c * cost u F

end OAI.NumberTheory.Vojta.Unbounded.Truncated
end
end
end


