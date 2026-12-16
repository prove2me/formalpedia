-- Prove2me | Definitions.hex_01.hex_8b.Def_OAIQ845VU014
-- name    : OAIQ845VU014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T06:01:45.140885+00:00
-- url     : https://prove2.me/theorems/018b95a5-e7d4-5833-91d5-72f97ae1e966
-- title:
--   Definitions bundle OAIQ845VU014 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1706 declarations of OpenAI's Lean: 1664 definitions, 20 inductive types or structures, 4 instances and 18 theorems. The definitions and types are `AlgebraicGeometry.Witness`, `OAI.NumberTheory.ABC.Cost.StackBound.carrierLayout`, `OAI.NumberTheory.ABC.Cost.UpperPrice.quad`, `OAI.NumberTheory.ABC.Transport.Box.boundary`, `OAI.NumberTheory.ABC.Transport.Box.margin`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wireBal`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair`, `OAI.NumberTheory.Transcendence.LineBundle.Covered`, `OAI.NumberTheory.Transcendence.Resolution.reduced_sym`, `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascalMatrix`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cooled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.fresh`, `OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.witt`, `OAI.NumberTheory.Vojta.Geometry.Resolves`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Family`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Good`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite.InterpolationBound`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Ride`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Shuttle`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Trip`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Assembly.Available`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Assembly.Label`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Assembly.good`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Code`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex.motion`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex.wire`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.ShiftBound`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.box`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJetBound`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Encoded`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Modest`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_214`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_215`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_216`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_217`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_218`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_219`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_221`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_222`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_223` and 1644 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_StackBoundProof`, `ABC_Cost_TailRectangle`, `ABC_Transport_BoxBoundary`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Price_Height_Obstruction`, `Transcendence_Geo_Proj_AmpleRel`, `Transcendence_Geo_Proj_ProjectiveClopen`, `Transcendence_Geo_Resolution_Filtration`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Vojta_Geometry_Birational_Resolution`, `Vojta_Geometry_Logarithmic_Chart`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_WittTransition_Filtration`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_Hermite`, `Vojta_Unbounded_LinearForms_Central_CentralShift`, `Vojta_Unbounded_LinearForms_Central_CoordinateRestriction`, `Vojta_Unbounded_LinearForms_Central_Localization`, `Vojta_Unbounded_LinearForms_Central_TaylorMatrix`, `Vojta_Unbounded_LinearForms_Encoding_ConstantJet`, `Vojta_Unbounded_LinearForms_Encoding_Denominators`, `Vojta_Unbounded_LinearForms_Encoding_SmallQuotient`, `Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients`, `Vojta_Unbounded_LinearForms_FiniteObstruction_Incompatibility`, `Vojta_Unbounded_LinearForms_FiniteObstruction_Lists`, `Vojta_Unbounded_LinearForms_FiniteObstruction_Synchronization`, `Vojta_Unbounded_LinearForms_FiniteObstruction_TwoStageTransport`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Coordinates`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Cosets`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Decoding`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Frames`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Interpolation`, `Vojta_Unbounded_LinearForms_HorizontalPacket_NormalForm`, `Vojta_Unbounded_LinearForms_HorizontalPacket_OrbitFrame`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Polarization`, `Vojta_Unbounded_LinearForms_HorizontalPacket_PolynomialTranslates`, `Vojta_Unbounded_LinearForms_HorizontalPacket_ProbeIdentities`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Robustness`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Transport`, `Vojta_Unbounded_LinearForms_HorizontalPacket_WeightComparison`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Weights`, `Vojta_Unbounded_LinearForms_JetCount_Substitution`, `Vojta_Unbounded_LinearForms_JointRadical`, `Vojta_Unbounded_LinearForms_LocalLoss`, `Vojta_Unbounded_LinearForms_ProbePlan_BaseChange`, `Vojta_Unbounded_LinearForms_ProbePlan_Matching`, `Vojta_Unbounded_LinearForms_ProbePlan_Recovery`, `Vojta_Unbounded_LinearForms_TransportPrice_DistinguishedTerm`, `Vojta_Unbounded_LinearForms_TransportPrice_Endpoint`, `Vojta_Unbounded_LinearForms_TransportPrice_StackTensor`, `Vojta_Unbounded_LinearForms_TransportPrice_Tail`, `Vojta_Unbounded_LinearForms_TransportPrice_UniformBounds`, `Vojta_Unbounded_LinearForms_UniformBoundOfObstruction`, `Vojta_Unbounded_Switch_Compactness`.
--
--   **Imports.** It imports the published bundle `Def_VojtaUnbounded`; the bundles `OAIQ845VU005`, `OAIQ845VU006`, `OAIQ845VU007`, `OAIQ845VU008` and `OAIQ845VU009` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ845VU018`; the statements `OAI.NumberTheory.Vojta.Geometry.exists_resolves_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Modest.sub_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_469_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_115_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_116_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_121_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_123_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_128_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_143_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_144_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_145_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_147_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_148_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_149_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_150_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_152_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_154_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_157_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_75_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_76_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_77_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_98_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encoded_of_quotient_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.of_params_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.trunc_of_jetAt_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine_s845` and `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.listObstruction_s845`; the proofs of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_s845`, `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Modest.sub_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_469_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_115_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_116_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_121_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_123_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_128_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_143_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_144_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_145_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_147_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_148_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_149_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_150_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_152_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_154_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_157_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_75_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_76_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_77_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_98_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encoded_of_quotient_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.hasse_of_trunc_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.trunc_of_jetAt_s845` and `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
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
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Monic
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
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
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
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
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
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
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
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.EulerProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Defs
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
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_14.hex_e3.Def_OAIQ845VU005
import Definitions.hex_d4.hex_72.Def_OAIQ845VU006
import Definitions.hex_48.hex_de.Def_OAIQ845VU007
import Definitions.hex_83.hex_6d.Def_OAIQ845VU008
import Definitions.hex_c3.hex_b5.Def_OAIQ845VU009

section
-- module Solutions.OAIQ845VU.ABC_Cost_StackBoundProof
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with "local" map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  (A L M T : Plane)

lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

abbrev carrierLayout {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

/-- Retrieve transport between A, T from carrier and auxiliary wires
sized to the mask fibres. -/
lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  -- Outer variables (x, y) live at A, T and compute their masks.
  -- Dummies (u, v) at L, M input to the carrier. On carrier
  -- support these have the claimed masks, and wire support
  -- makes their fibre indices match too, so (u, v) = (x, y).
  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [carrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, carrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

section
-- module Solutions.OAIQ845VU.ABC_Cost_TailRectangle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rectangle estimate from two ranks

`UpperPrice.cheap_rectangle` is the variant of the rectangle estimate
of Section 10 needed in Section 12.1.

We place packet legs at the bottom corners of the unit-width rectangle
and transport legs at the top corners. This placement is the midpoint of
a horizontal two-point placement and a vertical two-point placement.
Thus we can pay with a combination of two flattening ranks, with only
a constant overhead from the upper price midpoint rule.

We also incorporate the cost to move the packet legs out to A and T
(left and right, respectively).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

end OAI.NumberTheory.ABC.Cost.UpperPrice
end
end

section
-- module Solutions.OAIQ845VU.ABC_Transport_BoxBoundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask boxes: cardinality and boundary estimates

For the uniform measure on an integral box, an injection that rarely
leaves the box can be realized except on the rare set by a permutation.
If the displacement in each coordinate is small compared to the side
length, the boundary estimate is immediate by taking a union bound over
coordinates.

`match_left`, `match_right`: left and right multiplication by a fixed
element whose dilation is close to the identity. The only estimate on
the displacement we need is the matrix bound in `Dilation`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Box

open Real Decoder BoxAux

variable {s : ℕ} {L d B : ℝ}

/-- Width of boundary layer at a root. -/
def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊

def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r

end OAI.NumberTheory.ABC.Transport.Box
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

variable (X) [Nonempty X]

abbrev wireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable [Finite X]

lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Height_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From archimedean to finite-place obstruction

Suppose we have a purely archimedean obstruction to exponential
savings (`ArchOnly`). We upgrade to `ColdPrice.height`: finite
places, with cheap perturbations, enter the height inequality.

Idea. If height is violated at a high power, we can patch perturbations
for the different finite places by scalar linear combinations.
We now have an integral tensor T, and a cheaper Z, so that T-Z
at finite places and T at infinity fit some rates with negative
mean. We want to:

* Rescale T-Z to be integral, with (rescaled) T archimedean-small;
* Amplify the expansion T-Z at infinity to violate `ArchOnly`.

But: Z can have uncontrolled size at infinity. So *first* we
amplify at finite places, using T = (T-Z) + Z. This trades a small
change in rates for a situation with control (at worst exponential
size at infinity, with price gap growing linearly).

* `Pair.amplify`: the first (finite-place) amplification.
* `Pair.endgame`: the second (archimedean) amplification.
* `Pair.obstruction`: putting these together.
* `archOnly_height`: applying this to prove the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

variable [NumberField K]

/-- A tensor under consideration, with a cheap perturbation Z.
Finite-place bounds are estimated *with* the perturbation. -/
structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_AmpleRel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative ampleness

If L is ample over Y and Y has ample M, then L ⊗ f* M^n
is ample for n sufficiently large.
-/

section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line} {U V : X.Opens} {x : X}

/-- The point is covered by an ample-style affine open. -/
def Covered (L : X.Line) (x : X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_ProjectiveClopen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

open OAI.NumberTheory.Transcendence

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

def Witness (f : X ⟶ S) (T : Set X.Opens) : Prop :=
  ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
    p ≫ q = f ∧ IsProjective q ∧ ∀ V ∈ T, Sees p V

/-! ## Finite clopen gluing -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Euler's identity -/

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

def reduced_sym (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop :=
  ∀ r, Sharp H C (r*n) (a^r)

/-! ## Separation and primality -/

/-! ## Order of an ideal -/

/-! ## Order one -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace Fermion

open Matrix Finset

noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-! ## Gate extension -/

variable {D : Type}

namespace Params

variable (p : Params)

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

end

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Birational_Resolution
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log resolutions
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- A projective birational resolution with simple normal crossings
(reduced) inverse image of the boundary. Here X is intended proper integral
and D a proper closed subset. `SNC` includes smoothness. -/
structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  projective : IsProjective (f ≫ π)
  birat : Birat f
  snc : SNC (f ≫ π) (f ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

lemma mul_eq_inf {I J : X.IdealSheafData} (hI : I.IsCartier)
    (h : (I.comap J.subschemeι).IsCartier) :
    I * J = I ⊓ J := by
  apply ext_stalk
  intro x
  rw [stalk_mul, stalk_inf]
  by_cases hx : x ∈ J.support
  · obtain ⟨y, rfl⟩ := J.range_subschemeι.ge hx
    obtain ⟨a, _, ha⟩ := hI.exists_stalk (J.subschemeι y)
    let φ := J.subschemeι.mapOs y
    have hφ : φ a ∈ (J.subscheme.Os y)⁰ := by
      apply (h.principal y).of_le_span
      rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    rw [ha, ← ker_mapOs_subschemeι]
    refine le_antisymm Ideal.mul_le_inf ?_
    rintro b ⟨hb, hb'⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (show φ c = 0 from ?_)
    rw [← mul_cancel_left_mem_nonZeroDivisors hφ, mul_zero, ← map_mul]
    exact hb'
  · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hx
    rw [hx, Ideal.mul_top, inf_top_eq]

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

open CategoryTheory.Limits TopologicalSpace

open IsLocalRing

lemma ideal_map_injective (p : Y ⟶ X) [Flat p] (y : Y) :
    Function.Injective (Ideal.map (p.mapOs y)) :=
  letI := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  Ideal.map_injective_of_faithfullyFlat

open Filter Topology

lemma isCartier_of_etaleLocal {J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
      x ∈ Set.range p ∧ (J.comap p).IsCartier) : J.IsCartier := by
  refine isCartier_of_exists_span fun x => ?_
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hc⟩ := h x
  have hp (z : Y) : PrincipalCartier (J.stalk (p z)) :=
    principalCartier_of_faithfullyFlat _ (p.faithfullyFlat_mapOs z) (by
      rw [← stalk_comap]
      exact hc.principal z)
  obtain ⟨a, _, ha⟩ := hp y
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  refine ⟨s, hs, ?_⟩
  rw [← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  refine ((hc.fg.fgAt y).eventually_eq ((fgAt_span_singleton hs).comap p y)
    (by rw [stalk_comap, ha])).mono fun z hz => ?_
  rw [stalk_comap] at hz
  have e := ideal_map_injective p z hz
  exact ⟨e, (hp z).of_le_span e.le⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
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

lemma stalk_prod_active (I : ι → X.IdealSheafData) [Fintype (active x I)]
    {z : active x I → X.Os x} (hz : ∀ i : active x I, (I i).stalk x = Ideal.span {z i}) :
    (∏ i, I i).stalk x = Ideal.span {∏ i, z i} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  let s := Finset.univ.filter fun i => x ∈ (I i).support
  rw [← Finset.prod_subset (Finset.subset_univ s), Finset.prod_subtype s
    (p := fun i => x ∈ (I i).support) (by simp [s])]
  · exact Finset.prod_congr rfl fun i _ => hz i
  · intro i _ hi
    have : x ∉ (I i).support := fun h => hi (by simp [s, h])
    rw [mem_support_iff_stalk_ne_top, not_ne_iff] at this
    rw [this, Ideal.one_eq_top]

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_WittTransition_Filtration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

/-! ## Witt extension -/

section
open AddMonoidAlgebra

variable {p s : ℕ} [Fact p.Prime]

theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm

end

variable {p s : ℕ} [Fact p.Prime]

open AddMonoidAlgebra in
theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)


theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i

variable [CharP R p]

/-- A Witt extension of a filtration with extra allowance `a_j` in slot j
(measured in units `p ^ j`). -/
def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

abbrev Family (d s : ℕ) := ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p

variable (K : Type) [Field K] [NumberField K]

variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]

/-- Transport estimates between fixed lists. -/
structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ

/-- Existence of a transport between two fixed lists. -/
def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ

/-- Existence of transports in both directions between two fixed lists. -/
structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ

/-- Existence of transports between expanded lists of any length divisible by `D`. -/
structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Transport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

/-- Horizontal polynomial mask curve: right increment divisible
in each entry by the corresponding power of the parameter increment.
For jump zero there is no condition that needs to be checked. -/
structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r

/-- Mask group after reduction. -/
abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))

/-- Analog of `PacketSys` indexed by masks after reduction. -/
abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (Reduct d s p) p

/-- Pull back along reduction on integral masks. -/
def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }

variable [NeZero s]

/-- Dimensions and interpolation: any column at any point of a
horizontal curve extends polynomially at small cost in aperture. -/
structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)

def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Hermite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic Hermite transport

Variant of Main Lemma Horizontal interpolation, lines 2168–2184.

Starting from packet properties along a horizontal polynomial curve,
build a transport (with a return trip) between its values on an integer
grid and on the grid with an algebraic shift.

As for integral shifts in WJ, we change basis within each node of the
input grid (the packets are repeated there). We now also multiply the matrix
by a scalar to clear the new denominator from the shift. We retain linear-cost
height estimates in terms of house bounds for a fraction representation;
only the variable being shifted contributes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket

/-- Transport with algebraic shift. -/
def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_ConstantJet
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- The integer `y` is encoded by an ordinary polynomial `f` over ℤ and a shift `a`
with `f(a+X) = y` modulo the ideal `(X)^s`. In `r` variables.
Total degree `≤ D` (not just separate degree bounds).
Shift and degree cost `≤ cost`, coefficient cost `≤ J + cost`
(log cost, computed via house and via coefficient sum norm respectively). -/
def Encoded (s r : ℕ) {L : Type} [Field L] [NumberField L] (y : 𝓞 L)
    (J cost : ℝ) : Prop :=
  ∃ D ≥ s, ∃ H : ℝ, 1 + D ≤ H ∧ D * H ≤ cost ∧
    ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧ ‖f‖ ≤ Real.exp (J + cost) ∧
      ∃ a : Fin r → L,
        (∀ i, ∃ b c : 𝓞 L, c ≠ 0 ∧ a i * (c : L) = b ∧
          ∀ v : InfinitePlace L, v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
        ∀ α : Fin r →₀ ℕ, α.degree < s →
          eval₂Hom (Int.castRingHom L) a (hasse α f) = if α = 0 then (y : L) else 0

/-- Prescribed constant jet (integral input, final cost). -/
def ConstantJetBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ u : ℝ, 0 < u →
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ), 0 ≤ J →
        (∀ v : InfinitePlace L, v (y : L) ≤ Real.exp J) →
        Encoded s r y J (C * cost u L)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_CentralShift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)

def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val

/-- Some size and shape of mask group (depending only on Witt length
and number of encoding variables) permit central transport. The scale
and aperture then determine a constant controlling row costs uniformly
in the field and encoding input; after fixing those, shuttle lengths
may grow polynomially with the interpolation parameter `q`. -/
def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_TaylorMatrix
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Taylor-matrix motion

This is the horizontal motion `A_F` of Main, §“From a constant Taylor
expansion to a central translation”. The rows are the Taylor expansions
of a list of polynomials: `F`, followed by all monomials of degree
less than `s` in decreasing degree order. Therefore any linear combination
of rows is another Taylor expansion. In particular changing coordinates
by `A_F(t)⁻¹` gives polynomials with standard basis vectors as their
rows at `t`. At `t'` close to `t`, entries in each such row with lower
degrees than the designated entry must vanish to order at least the gap
in degree (for the top row, declared to have degree `s`, this follows
from vanishing through degrees less than `s` at `t`). This proves
horizontality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]

/-- Matrix of Taylor coefficients (column 0 reserved). -/
def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_CoordinateRestriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate wires

Feed the Taylor motion into the horizontal interpolation lemma along
any of the coordinate lines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)

/-- The motion evaluated on a coordinate line. -/
def wire : G d (Polynomial R) :=
  J.motion F (axis base i)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_Localization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localizing an encoding

Work with intermediate masks over a localization of the ring of integers,
inverting just a common denominator for the shifts. Thus we can reduce
modulo all sufficiently large primes of interest.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K]

/-- Data of a constant jet with bounds, over a suitable ring. `W`
here will be the total budget. -/
structure Code (s r : ℕ) (y : 𝓞 K) (W : ℝ)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R] where
  D : ℕ
  s_le : s ≤ D
  H : ℝ
  D_le : 1 + D ≤ H
  budget : D * H ≤ W
  f : MvPolynomial (Fin r) ℤ
  deg : f.totalDegree ≤ D
  size : ‖f‖ ≤ Real.exp W
  t : Fin r → R
  shift (i) : ∃ b c : 𝓞 K, c ≠ 0 ∧
    algebraMap (𝓞 K) R c * t i = algebraMap (𝓞 K) R b ∧
    ∀ v : InfinitePlace K, v b ≤ Real.exp H ∧ v c ≤ Real.exp H
  jet : Jet s f t (algebraMap (𝓞 K) R y)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Interpolation -/

variable {idx : κ → Mon ι m}

/-- Columns: chosen monomials. Rows: Taylor coefficients at chosen points. -/
def jetMat (s : ℕ) (q : ν → Mon ι m) (z : κ → ι → R) :
    Matrix (κ × Mon ι (s - 1)) ν R :=
  Matrix.of fun i j => coeffVec _ (translate (z i.1) (monomial (q j).val 1)) i.2

variable {K : Type*} [Field K]

/-! ## Jet at an integral point -/

/-- First Taylor coefficients. -/
@[expose] def jetAt (s : ℕ) (b : ι → R) :
    MvPolynomial ι ℤ →+ (Mon ι (s - 1) → R) :=
  (coeffVec _).toAddMonoidHom.comp (expandAt b).toAddMonoidHom

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def _root_.ec43541_3918_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_3918_1_1

@[reducible] noncomputable def _root_.ec43541_3918_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_5

@[reducible] noncomputable def _root_.ec43541_3918_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec43541_3918_1_13

@[reducible] noncomputable def _root_.ec43541_3918_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec43541_3918_1_3

@[reducible] noncomputable def _root_.ec43541_3918_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec43541_3918_1_2

@[reducible] noncomputable def _root_.ec43541_3918_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_22

@[reducible] noncomputable def _root_.ec43541_3918_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_14

@[reducible] noncomputable def _root_.ec43541_3918_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_22

@[reducible] noncomputable def _root_.ec43541_3918_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_14

@[reducible] noncomputable def _root_.ec43541_3918_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_17

@[reducible] noncomputable def _root_.ec43541_3918_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_17

@[reducible] noncomputable def _root_.ec43541_3918_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_16

@[reducible] noncomputable def _root_.ec43541_3918_1_35 :
    Nat :=
  ec43541_3918_1_30 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_36 :
    Nat :=
  ec43541_3918_1_27 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_37 :
    Nat :=
  ec43541_3918_1_29 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_3918_1_19

@[reducible] noncomputable def _root_.ec43541_3918_1_40 :
    Nat :=
  ec43541_3918_1_26 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_41 :
    Nat :=
  ec43541_3918_1_25 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) ec43541_3918_1_20

@[reducible] noncomputable def _root_.ec43541_3918_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_3918_1_15

@[reducible] noncomputable def _root_.ec43541_3918_1_46 :
    Nat :=
  ec43541_3918_1_31 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec43541_3918_1_24

@[reducible] noncomputable def _root_.ec43541_3918_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_43

@[reducible] noncomputable def _root_.ec43541_3918_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_39

@[reducible] noncomputable def _root_.ec43541_3918_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_45

@[reducible] noncomputable def _root_.ec43541_3918_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_39

@[reducible] noncomputable def _root_.ec43541_3918_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_43

@[reducible] noncomputable def _root_.ec43541_3918_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_45

@[reducible] noncomputable def _root_.ec43541_3918_1_63 :
    Nat :=
  ec43541_3918_1_61 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_64 :
    Nat :=
  ec43541_3918_1_29 ec43541_3918_1_0

@[reducible] noncomputable def _root_.ec43541_3918_1_65 :
    Nat :=
  Nat.mul (nat_lit 70) ec43541_3918_1_41

@[reducible] noncomputable def _root_.ec43541_3918_1_66 :
    Nat :=
  ec43541_3918_1_27 ec43541_3918_1_8

@[reducible] noncomputable def _root_.ec43541_3918_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_3918_1_39

@[reducible] noncomputable def _root_.ec43541_3918_1_68 :
    Nat :=
  Nat.mul (nat_lit 31) ec43541_3918_1_35

@[reducible] noncomputable def _root_.ec43541_3918_1_69 :
    Nat :=
  ec43541_3918_1_62 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_70 :
    Nat :=
  ec43541_3918_1_58 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_71 :
    Nat :=
  ec43541_3918_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_72 :
    Nat :=
  ec43541_3918_1_26 ec43541_3918_1_0

@[reducible] noncomputable def _root_.ec43541_3918_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_3918_1_46

@[reducible] noncomputable def _root_.ec43541_3918_1_74 :
    Nat :=
  ec43541_3918_1_52 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_33

@[reducible] noncomputable def _root_.ec43541_3918_1_76 :
    Nat :=
  ec43541_3918_1_25 ec43541_3918_1_8

@[reducible] noncomputable def _root_.ec43541_3918_1_77 :
    Nat :=
  ec43541_3918_1_31 ec43541_3918_1_13

@[reducible] noncomputable def _root_.ec43541_3918_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) ec43541_3918_1_48

@[reducible] noncomputable def _root_.ec43541_3918_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_67

@[reducible] noncomputable def _root_.ec43541_3918_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_78

@[reducible] noncomputable def _root_.ec43541_3918_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_78

@[reducible] noncomputable def _root_.ec43541_3918_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_67

@[reducible] noncomputable def _root_.ec43541_3918_1_83 :
    Nat :=
  ec43541_3918_1_58 ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_84 :
    Nat :=
  ec43541_3918_1_62 ec43541_3918_1_1

@[reducible] noncomputable def _root_.ec43541_3918_1_85 :
    Nat :=
  ec43541_3918_1_61 ec43541_3918_1_3

@[reducible] noncomputable def _root_.ec43541_3918_1_86 :
    Nat :=
  Nat.mul (nat_lit 32) ec43541_3918_1_74

@[reducible] noncomputable def _root_.ec43541_3918_1_89 :
    Nat :=
  ec43541_3918_1_82 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_91 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_3918_1_66

@[reducible] noncomputable def _root_.ec43541_3918_1_92 :
    Nat :=
  ec43541_3918_1_79 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_93 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_3918_1_64

@[reducible] noncomputable def _root_.ec43541_3918_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_75

@[reducible] noncomputable def _root_.ec43541_3918_1_96 :
    Nat :=
  ec43541_3918_1_54 ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_98 :
    Nat :=
  ec43541_3918_1_81 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_101 :
    Nat :=
  ec43541_3918_1_80 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_102 :
    Nat :=
  ec43541_3918_1_52 ec43541_3918_1_3

@[reducible] noncomputable def _root_.ec43541_3918_1_103 :
    Nat :=
  Nat.mul (nat_lit 2) ec43541_3918_1_72

@[reducible] noncomputable def _root_.ec43541_3918_1_104 :
    Nat → Nat :=
  Nat.add ec43541_3918_1_93

@[reducible] noncomputable def _root_.ec43541_3918_1_105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29)) ec43541_3918_1_73

@[reducible] noncomputable def _root_.ec43541_3918_1_106 :
    Nat :=
  Nat.mul (nat_lit 2) ec43541_3918_1_96

@[reducible] noncomputable def _root_.ec43541_3918_1_107 :
    Nat :=
  ec43541_3918_1_80 ec43541_3918_1_2

@[reducible] noncomputable def _root_.ec43541_3918_1_108 :
    Nat :=
  ec43541_3918_1_57 ec43541_3918_1_15

@[reducible] noncomputable def _root_.ec43541_3918_1_109 :
    Nat :=
  ec43541_3918_1_54 ec43541_3918_1_19

@[reducible] noncomputable def _root_.ec43541_3918_1_110 :
    Nat :=
  ec43541_3918_1_79 ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_95

@[reducible] noncomputable def _root_.ec43541_3918_1_112 :
    Nat :=
  ec43541_3918_1_58 ec43541_3918_1_19

@[reducible] noncomputable def _root_.ec43541_3918_1_113 :
    Nat :=
  ec43541_3918_1_61 ec43541_3918_1_20

@[reducible] noncomputable def _root_.ec43541_3918_1_114 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_3918_1_101

@[reducible] noncomputable def _root_.ec43541_3918_1_115 :
    Nat :=
  Nat.mul (nat_lit 7) ec43541_3918_1_101

@[reducible] noncomputable def _root_.ec43541_3918_1_116 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_3918_1_98

@[reducible] noncomputable def _root_.ec43541_3918_1_117 :
    Nat :=
  ec43541_3918_1_82 ec43541_3918_1_12

@[reducible] noncomputable def _root_.ec43541_3918_1_118 :
    Nat :=
  ec43541_3918_1_62 ec43541_3918_1_15

@[reducible] noncomputable def _root_.ec43541_3918_1_119 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_3918_1_92

@[reducible] noncomputable def _root_.ec43541_3918_1_120 :
    Nat :=
  ec43541_3918_1_10 ec43541_3918_1_93

@[reducible] noncomputable def _root_.ec43541_3918_1_121 :
    Nat :=
  ec43541_3918_1_82 ec43541_3918_1_19

@[reducible] noncomputable def _root_.ec43541_3918_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_111

@[reducible] noncomputable def _root_.ec43541_3918_1_123 :
    Nat :=
  ec43541_3918_1_80 ec43541_3918_1_24

@[reducible] noncomputable def _root_.ec43541_3918_1_124 :
    Nat :=
  ec43541_3918_1_81 ec43541_3918_1_24

@[reducible] noncomputable def _root_.ec43541_3918_1_125 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_3918_1_117

@[reducible] noncomputable def _root_.ec43541_3918_1_126 :
    Nat :=
  ec43541_3918_1_4 ec43541_3918_1_114

@[reducible] noncomputable def _root_.ec43541_3918_1_127 :
    Nat :=
  ec43541_3918_1_79 ec43541_3918_1_39

@[reducible] noncomputable def _root_.ec43541_3918_1_128 :
    Nat :=
  ec43541_3918_1_82 ec43541_3918_1_39

@[reducible] noncomputable def _root_.ec43541_3918_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_122

@[reducible] noncomputable def _root_.ec43541_3918_1_130 :
    Nat :=
  ec43541_3918_1_80 ec43541_3918_1_48

@[reducible] noncomputable def _root_.ec43541_3918_1_131 :
    Nat :=
  ec43541_3918_1_81 ec43541_3918_1_48

@[reducible] noncomputable def _root_.ec43541_3918_1_132 :
    Nat :=
  Nat.add ec43541_3918_1_124 (nat_lit 0)

@[reducible] noncomputable def _root_.ec43541_3918_1_133 :
    Nat :=
  Nat.mul (nat_lit 10) ec43541_3918_1_131

@[reducible] noncomputable def _root_.ec43541_3918_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) ec43541_3918_1_129

@[reducible] noncomputable def _root_.ec43541_3918_1_136 :
    Nat :=
  Nat.add ec43541_3918_1_72 ec43541_3918_1_72

@[reducible] noncomputable def _root_.ec43541_3918_1_138 :
    Nat :=
  Nat.mul (nat_lit 5) ec43541_3918_1_130

@[reducible] noncomputable def _root_.ec43541_3918_1_139 :
    Nat :=
  Nat.add ec43541_3918_1_68 ec43541_3918_1_77

@[reducible] noncomputable def _root_.ec43541_3918_1_140 :
    Nat :=
  Nat.add ec43541_3918_1_103 ec43541_3918_1_37

@[reducible] noncomputable def _root_.ec43541_3918_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_3918_1_135

@[reducible] noncomputable def _root_.ec43541_3918_1_142 :
    Nat :=
  ec43541_3918_1_11 ec43541_3918_1_132

@[reducible] noncomputable def _root_.ec43541_3918_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_3918_1_135

@[reducible] noncomputable def _root_.ec43541_3918_1_144 :
    Nat :=
  ec43541_3918_1_143 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_146 :
    Nat :=
  ec43541_3918_1_141 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec43541_3918_1_145

@[reducible] noncomputable def _root_.ec43541_3918_1_148 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_5

@[reducible] noncomputable def _root_.ec43541_3918_1_149 :
    Nat :=
  Nat.add ec43541_3918_1_86 ec43541_3918_1_85

@[reducible] noncomputable def _root_.ec43541_3918_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec43541_3918_1_145

@[reducible] noncomputable def _root_.ec43541_3918_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec43541_3918_1_145

@[reducible] noncomputable def _root_.ec43541_3918_1_152 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_5

@[reducible] noncomputable def _root_.ec43541_3918_1_153 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_3918_1_144

@[reducible] noncomputable def _root_.ec43541_3918_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_3918_1_146

@[reducible] noncomputable def _root_.ec43541_3918_1_155 :
    Nat :=
  Nat.mul (nat_lit 70) ec43541_3918_1_146

@[reducible] noncomputable def _root_.ec43541_3918_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec43541_3918_1_145

@[reducible] noncomputable def _root_.ec43541_3918_1_157 :
    Nat :=
  Nat.add ec43541_3918_1_71 ec43541_3918_1_108

@[reducible] noncomputable def _root_.ec43541_3918_1_158 :
    Nat :=
  Nat.add ec43541_3918_1_63 ec43541_3918_1_113

@[reducible] noncomputable def _root_.ec43541_3918_1_159 :
    Nat :=
  Nat.add ec43541_3918_1_69 ec43541_3918_1_108

@[reducible] noncomputable def _root_.ec43541_3918_1_160 :
    Nat :=
  Nat.add ec43541_3918_1_70 ec43541_3918_1_106

@[reducible] noncomputable def _root_.ec43541_3918_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec43541_3918_1_145

@[reducible] noncomputable def _root_.ec43541_3918_1_162 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_16

@[reducible] noncomputable def _root_.ec43541_3918_1_163 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_16

@[reducible] noncomputable def _root_.ec43541_3918_1_164 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189)) ec43541_3918_1_154

@[reducible] noncomputable def _root_.ec43541_3918_1_165 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_33

@[reducible] noncomputable def _root_.ec43541_3918_1_166 :
    Nat :=
  Nat.add ec43541_3918_1_116 ec43541_3918_1_107

@[reducible] noncomputable def _root_.ec43541_3918_1_167 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_33

@[reducible] noncomputable def _root_.ec43541_3918_1_168 :
    Nat :=
  Nat.mul (nat_lit 1) ec43541_3918_1_163

@[reducible] noncomputable def _root_.ec43541_3918_1_169 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_3918_1_162

@[reducible] noncomputable def _root_.ec43541_3918_1_170 :
    Nat :=
  Nat.add ec43541_3918_1_109 ec43541_3918_1_109

@[reducible] noncomputable def _root_.ec43541_3918_1_171 :
    Nat :=
  Nat.add ec43541_3918_1_136 ec43541_3918_1_37

@[reducible] noncomputable def _root_.ec43541_3918_1_172 :
    Nat :=
  Nat.mul (nat_lit 2) ec43541_3918_1_163

@[reducible] noncomputable def _root_.ec43541_3918_1_173 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_75

@[reducible] noncomputable def _root_.ec43541_3918_1_174 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_75

@[reducible] noncomputable def _root_.ec43541_3918_1_175 :
    Nat :=
  ec43541_3918_1_11 ec43541_3918_1_166

@[reducible] noncomputable def _root_.ec43541_3918_1_177 :
    Nat :=
  Nat.add ec43541_3918_1_110 ec43541_3918_1_127

@[reducible] noncomputable def _root_.ec43541_3918_1_178 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_95

@[reducible] noncomputable def _root_.ec43541_3918_1_179 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_95

@[reducible] noncomputable def _root_.ec43541_3918_1_180 :
    Nat :=
  Nat.add ec43541_3918_1_119 ec43541_3918_1_128

@[reducible] noncomputable def _root_.ec43541_3918_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec43541_3918_1_51 ec43541_3918_1_161

@[reducible] noncomputable def _root_.ec43541_3918_1_182 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_111

@[reducible] noncomputable def _root_.ec43541_3918_1_183 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_111

@[reducible] noncomputable def _root_.ec43541_3918_1_184 :
    Nat :=
  Nat.add ec43541_3918_1_133 ec43541_3918_1_115

@[reducible] noncomputable def _root_.ec43541_3918_1_185 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_122

@[reducible] noncomputable def _root_.ec43541_3918_1_186 :
    Nat :=
  Nat.add ec43541_3918_1_84 ec43541_3918_1_157

@[reducible] noncomputable def _root_.ec43541_3918_1_187 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_122

@[reducible] noncomputable def _root_.ec43541_3918_1_188 :
    Nat :=
  Nat.add ec43541_3918_1_102 ec43541_3918_1_158

@[reducible] noncomputable def _root_.ec43541_3918_1_189 :
    Nat :=
  ec43541_3918_1_4 ec43541_3918_1_184

@[reducible] noncomputable def _root_.ec43541_3918_1_191 :
    Nat :=
  ec43541_3918_1_141 ec43541_3918_1_129

@[reducible] noncomputable def _root_.ec43541_3918_1_192 :
    Nat :=
  ec43541_3918_1_143 ec43541_3918_1_129

@[reducible] noncomputable def _root_.ec43541_3918_1_193 :
    Nat :=
  Nat.add ec43541_3918_1_83 ec43541_3918_1_170

@[reducible] noncomputable def _root_.ec43541_3918_1_194 :
    Nat :=
  ec43541_3918_1_104 ec43541_3918_1_171

@[reducible] noncomputable def _root_.ec43541_3918_1_195 :
    Nat :=
  ec43541_3918_1_10 ec43541_3918_1_193

@[reducible] noncomputable def _root_.ec43541_3918_1_202 :
    Nat :=
  Nat.add ec43541_3918_1_177 ec43541_3918_1_121

@[reducible] noncomputable def _root_.ec43541_3918_1_203 :
    Nat :=
  Nat.add ec43541_3918_1_175 ec43541_3918_1_126

@[reducible] noncomputable def _root_.ec43541_3918_1_204 :
    Nat :=
  Nat.add ec43541_3918_1_169 ec43541_3918_1_155

@[reducible] noncomputable def _root_.ec43541_3918_1_205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec43541_3918_1_204

@[reducible] noncomputable def _root_.ec43541_3918_1_206 :
    Nat :=
  Nat.add ec43541_3918_1_178 ec43541_3918_1_148

@[reducible] noncomputable def _root_.ec43541_3918_1_207 :
    Nat :=
  Nat.add ec43541_3918_1_142 ec43541_3918_1_189

@[reducible] noncomputable def _root_.ec43541_3918_1_208 :
    Nat :=
  Nat.add ec43541_3918_1_174 ec43541_3918_1_168

@[reducible] noncomputable def _root_.ec43541_3918_1_209 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_206

@[reducible] noncomputable def _root_.ec43541_3918_1_210 :
    Nat :=
  Nat.add ec43541_3918_1_153 ec43541_3918_1_185

@[reducible] noncomputable def _root_.ec43541_3918_1_211 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_210

@[reducible] noncomputable def _root_.ec43541_3918_1_212 :
    Nat :=
  Nat.add ec43541_3918_1_167 ec43541_3918_1_187

@[reducible] noncomputable def _root_.ec43541_3918_1_213 :
    Nat :=
  Nat.add ec43541_3918_1_191 ec43541_3918_1_172

@[reducible] noncomputable def _root_.ec43541_3918_1_214 :
    Nat :=
  Nat.add ec43541_3918_1_183 ec43541_3918_1_179

@[reducible] noncomputable def _root_.ec43541_3918_1_215 :
    Nat :=
  Nat.add ec43541_3918_1_192 ec43541_3918_1_165

@[reducible] noncomputable def _root_.ec43541_3918_1_216 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_215

@[reducible] noncomputable def _root_.ec43541_3918_1_217 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_214

@[reducible] noncomputable def _root_.ec43541_3918_1_218 :
    Nat :=
  Nat.add ec43541_3918_1_180 ec43541_3918_1_202

@[reducible] noncomputable def _root_.ec43541_3918_1_219 :
    Nat :=
  Nat.add ec43541_3918_1_152 ec43541_3918_1_208

@[reducible] noncomputable def _root_.ec43541_3918_1_220 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_219

@[reducible] noncomputable def _root_.ec43541_3918_1_221 :
    Nat :=
  Nat.add ec43541_3918_1_216 ec43541_3918_1_164

@[reducible] noncomputable def _root_.ec43541_3918_1_222 :
    Nat :=
  Nat.add ec43541_3918_1_173 ec43541_3918_1_213

@[reducible] noncomputable def _root_.ec43541_3918_1_223 :
    Nat :=
  Nat.add ec43541_3918_1_212 ec43541_3918_1_182

@[reducible] noncomputable def _root_.ec43541_3918_1_224 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_222

@[reducible] noncomputable def _root_.ec43541_3918_1_225 :
    Nat :=
  ec43541_3918_1_6 ec43541_3918_1_223

@[reducible] noncomputable def _root_.ec43541_3918_1_226 :
    Nat :=
  Nat.add ec43541_3918_1_205 ec43541_3918_1_217

@[reducible] noncomputable def _root_.ec43541_3918_1_228 :
    Nat :=
  Nat.add ec43541_3918_1_225 ec43541_3918_1_211

@[reducible] noncomputable def _root_.ec43541_3918_1_229 :
    Nat :=
  Nat.add ec43541_3918_1_220 ec43541_3918_1_224

@[reducible] noncomputable def _root_.ec43541_3918_1_230 :
    Nat :=
  Nat.add ec43541_3918_1_221 ec43541_3918_1_226

@[reducible] noncomputable def _root_.ec43541_3918_1_231 :
    Nat :=
  Nat.add ec43541_3918_1_209 ec43541_3918_1_229

@[reducible] noncomputable def _root_.ec43541_3918_1_232 :
    Nat :=
  Nat.add ec43541_3918_1_228 ec43541_3918_1_231

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-- Size control on an integer polynomial and all the Taylor coefficients. -/
structure Modest (b : ι → 𝓞 L) (M : ℕ) (R : ℝ) (p : MvPolynomial ι ℤ) : Prop where
  deg : p.totalDegree ≤ M
  norm_le : ‖p‖ ≤ exp R
  coeff_le (α : ι →₀ ℕ) (v : InfinitePlace L) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ exp R

/-! ## Boxes -/

@[reducible] noncomputable def _root_.ec43541_7572_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_2

@[reducible] noncomputable def _root_.ec43541_7572_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_5

@[reducible] noncomputable def _root_.ec43541_7572_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_6

@[reducible] noncomputable def _root_.ec43541_7572_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_8

@[reducible] noncomputable def _root_.ec43541_7572_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_10

@[reducible] noncomputable def _root_.ec43541_7572_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_14

@[reducible] noncomputable def _root_.ec43541_7572_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_15

@[reducible] noncomputable def _root_.ec43541_7572_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_18

@[reducible] noncomputable def _root_.ec43541_7572_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_19

@[reducible] noncomputable def _root_.ec43541_7572_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4028) ec43541_7572_1_20

@[reducible] noncomputable def _root_.ec43541_7572_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_21

@[reducible] noncomputable def _root_.ec43541_7572_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7572_1_22

@[reducible] noncomputable def _root_.ec43541_7572_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7572_1_22

@[reducible] noncomputable def _root_.ec43541_7572_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_23

@[reducible] noncomputable def _root_.ec43541_7572_1_27 :
    Nat :=
  ec43541_7572_1_24 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_28 :
    Nat :=
  ec43541_7572_1_25 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_29 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_1

@[reducible] noncomputable def _root_.ec43541_7572_1_31 :
    Nat :=
  Nat.mul (nat_lit 69) ec43541_7572_1_28

@[reducible] noncomputable def _root_.ec43541_7572_1_32 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_1

@[reducible] noncomputable def _root_.ec43541_7572_1_33 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7572_1_27

@[reducible] noncomputable def _root_.ec43541_7572_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) ec43541_7572_1_26

@[reducible] noncomputable def _root_.ec43541_7572_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7572_1_34

@[reducible] noncomputable def _root_.ec43541_7572_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7572_1_34

@[reducible] noncomputable def _root_.ec43541_7572_1_37 :
    Nat :=
  ec43541_7572_1_35 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7572_1_29

@[reducible] noncomputable def _root_.ec43541_7572_1_40 :
    Nat :=
  ec43541_7572_1_36 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7572_1_41 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_5

@[reducible] noncomputable def _root_.ec43541_7572_1_42 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_5

@[reducible] noncomputable def _root_.ec43541_7572_1_43 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 206)) ec43541_7572_1_33

@[reducible] noncomputable def _root_.ec43541_7572_1_44 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_8

@[reducible] noncomputable def _root_.ec43541_7572_1_45 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_7572_1_41

@[reducible] noncomputable def _root_.ec43541_7572_1_46 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_2

@[reducible] noncomputable def _root_.ec43541_7572_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec43541_7572_1_39

@[reducible] noncomputable def _root_.ec43541_7572_1_48 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_2

@[reducible] noncomputable def _root_.ec43541_7572_1_49 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_8

@[reducible] noncomputable def _root_.ec43541_7572_1_50 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_7572_1_42

@[reducible] noncomputable def _root_.ec43541_7572_1_52 :
    Nat :=
  ec43541_7572_1_3 ec43541_7572_1_38

@[reducible] noncomputable def _root_.ec43541_7572_1_54 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_6

@[reducible] noncomputable def _root_.ec43541_7572_1_55 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_14

@[reducible] noncomputable def _root_.ec43541_7572_1_56 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_6

@[reducible] noncomputable def _root_.ec43541_7572_1_57 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_14

@[reducible] noncomputable def _root_.ec43541_7572_1_58 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_10

@[reducible] noncomputable def _root_.ec43541_7572_1_59 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_18

@[reducible] noncomputable def _root_.ec43541_7572_1_60 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_18

@[reducible] noncomputable def _root_.ec43541_7572_1_61 :
    Nat :=
  Nat.mul (nat_lit 8) ec43541_7572_1_56

@[reducible] noncomputable def _root_.ec43541_7572_1_62 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_15

@[reducible] noncomputable def _root_.ec43541_7572_1_63 :
    Nat :=
  ec43541_7572_1_24 ec43541_7572_1_20

@[reducible] noncomputable def _root_.ec43541_7572_1_64 :
    Nat :=
  ec43541_7572_1_25 ec43541_7572_1_20

@[reducible] noncomputable def _root_.ec43541_7572_1_65 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_15

@[reducible] noncomputable def _root_.ec43541_7572_1_66 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_19

@[reducible] noncomputable def _root_.ec43541_7572_1_67 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_19

@[reducible] noncomputable def _root_.ec43541_7572_1_68 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_21

@[reducible] noncomputable def _root_.ec43541_7572_1_69 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_21

@[reducible] noncomputable def _root_.ec43541_7572_1_70 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_23

@[reducible] noncomputable def _root_.ec43541_7572_1_71 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_23

@[reducible] noncomputable def _root_.ec43541_7572_1_72 :
    Nat :=
  ec43541_7572_1_35 ec43541_7572_1_26

@[reducible] noncomputable def _root_.ec43541_7572_1_73 :
    Nat :=
  ec43541_7572_1_36 ec43541_7572_1_26

@[reducible] noncomputable def _root_.ec43541_7572_1_74 :
    Nat :=
  Nat.add ec43541_7572_1_31 ec43541_7572_1_50

@[reducible] noncomputable def _root_.ec43541_7572_1_75 :
    Nat :=
  Nat.add ec43541_7572_1_40 ec43541_7572_1_48

@[reducible] noncomputable def _root_.ec43541_7572_1_76 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec43541_7572_1_74

@[reducible] noncomputable def _root_.ec43541_7572_1_77 :
    Nat :=
  Nat.add ec43541_7572_1_43 ec43541_7572_1_52

@[reducible] noncomputable def _root_.ec43541_7572_1_78 :
    Nat :=
  Nat.add ec43541_7572_1_49 ec43541_7572_1_45

@[reducible] noncomputable def _root_.ec43541_7572_1_79 :
    Nat :=
  Nat.add ec43541_7572_1_32 ec43541_7572_1_63

@[reducible] noncomputable def _root_.ec43541_7572_1_80 :
    Nat :=
  Nat.add ec43541_7572_1_61 ec43541_7572_1_46

@[reducible] noncomputable def _root_.ec43541_7572_1_81 :
    Nat :=
  ec43541_7572_1_3 ec43541_7572_1_79

@[reducible] noncomputable def _root_.ec43541_7572_1_83 :
    Nat :=
  Nat.add ec43541_7572_1_55 ec43541_7572_1_59

@[reducible] noncomputable def _root_.ec43541_7572_1_84 :
    Nat :=
  Nat.add ec43541_7572_1_64 ec43541_7572_1_57

@[reducible] noncomputable def _root_.ec43541_7572_1_86 :
    Nat :=
  ec43541_7572_1_3 ec43541_7572_1_84

@[reducible] noncomputable def _root_.ec43541_7572_1_87 :
    Nat :=
  Nat.add ec43541_7572_1_73 ec43541_7572_1_37

@[reducible] noncomputable def _root_.ec43541_7572_1_88 :
    Nat :=
  Nat.add ec43541_7572_1_67 ec43541_7572_1_65

@[reducible] noncomputable def _root_.ec43541_7572_1_89 :
    Nat :=
  Nat.add ec43541_7572_1_70 ec43541_7572_1_58

@[reducible] noncomputable def _root_.ec43541_7572_1_90 :
    Nat :=
  Nat.add ec43541_7572_1_62 ec43541_7572_1_69

@[reducible] noncomputable def _root_.ec43541_7572_1_91 :
    Nat :=
  Nat.add ec43541_7572_1_71 ec43541_7572_1_72

@[reducible] noncomputable def _root_.ec43541_7572_1_92 :
    Nat :=
  Nat.add ec43541_7572_1_78 ec43541_7572_1_60

@[reducible] noncomputable def _root_.ec43541_7572_1_93 :
    Nat :=
  Nat.add ec43541_7572_1_83 ec43541_7572_1_44

@[reducible] noncomputable def _root_.ec43541_7572_1_94 :
    Nat :=
  Nat.add ec43541_7572_1_75 ec43541_7572_1_66

@[reducible] noncomputable def _root_.ec43541_7572_1_95 :
    Nat :=
  ec43541_7572_1_3 ec43541_7572_1_92

@[reducible] noncomputable def _root_.ec43541_7572_1_96 :
    Nat :=
  ec43541_7572_1_3 ec43541_7572_1_93

@[reducible] noncomputable def _root_.ec43541_7572_1_97 :
    Nat :=
  Nat.add ec43541_7572_1_76 ec43541_7572_1_81

@[reducible] noncomputable def _root_.ec43541_7572_1_98 :
    Nat :=
  Nat.add ec43541_7572_1_68 ec43541_7572_1_91

@[reducible] noncomputable def _root_.ec43541_7572_1_99 :
    Nat :=
  Nat.add ec43541_7572_1_87 ec43541_7572_1_80

@[reducible] noncomputable def _root_.ec43541_7572_1_100 :
    Nat :=
  Nat.add ec43541_7572_1_95 ec43541_7572_1_77

@[reducible] noncomputable def _root_.ec43541_7572_1_101 :
    Nat :=
  Nat.add ec43541_7572_1_86 ec43541_7572_1_96

@[reducible] noncomputable def _root_.ec43541_7572_1_102 :
    Nat :=
  Nat.add ec43541_7572_1_94 ec43541_7572_1_89

@[reducible] noncomputable def _root_.ec43541_7572_1_103 :
    Nat :=
  Nat.add ec43541_7572_1_90 ec43541_7572_1_98

@[reducible] noncomputable def _root_.ec43541_7572_1_104 :
    Nat :=
  Nat.add ec43541_7572_1_88 ec43541_7572_1_102

@[reducible] noncomputable def _root_.ec43541_7572_1_105 :
    Nat :=
  Nat.add ec43541_7572_1_97 ec43541_7572_1_101

@[reducible] noncomputable def _root_.ec43541_7572_1_106 :
    Nat :=
  Nat.add ec43541_7572_1_99 ec43541_7572_1_103

@[reducible] noncomputable def _root_.ec43541_7669_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) ec43541_7669_1_13

@[reducible] noncomputable def _root_.ec43541_7669_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_7669_1_9

@[reducible] noncomputable def _root_.ec43541_7669_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_6 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_1

@[reducible] noncomputable def _root_.ec43541_7669_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_3

@[reducible] noncomputable def _root_.ec43541_7669_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_21

@[reducible] noncomputable def _root_.ec43541_7669_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_21

@[reducible] noncomputable def _root_.ec43541_7669_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec43541_7669_1_25

@[reducible] noncomputable def _root_.ec43541_7669_1_34 :
    Nat :=
  ec43541_7669_1_32 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_35 :
    Nat :=
  ec43541_7669_1_29 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_24

@[reducible] noncomputable def _root_.ec43541_7669_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) ec43541_7669_1_16

@[reducible] noncomputable def _root_.ec43541_7669_1_39 :
    Nat :=
  ec43541_7669_1_30 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_20

@[reducible] noncomputable def _root_.ec43541_7669_1_41 :
    Nat :=
  ec43541_7669_1_26 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_7669_1_17

@[reducible] noncomputable def _root_.ec43541_7669_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_43

@[reducible] noncomputable def _root_.ec43541_7669_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_43

@[reducible] noncomputable def _root_.ec43541_7669_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_47

@[reducible] noncomputable def _root_.ec43541_7669_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_47

@[reducible] noncomputable def _root_.ec43541_7669_1_59 :
    Nat :=
  ec43541_7669_1_51 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_60 :
    Nat :=
  ec43541_7669_1_50 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_62 :
    Nat :=
  Nat.mul (nat_lit 2) ec43541_7669_1_39

@[reducible] noncomputable def _root_.ec43541_7669_1_64 :
    Nat :=
  Nat.mul (nat_lit 70) ec43541_7669_1_41

@[reducible] noncomputable def _root_.ec43541_7669_1_66 :
    Nat :=
  ec43541_7669_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 160) ec43541_7669_1_33

@[reducible] noncomputable def _root_.ec43541_7669_1_69 :
    Nat :=
  ec43541_7669_1_32 ec43541_7669_1_11

@[reducible] noncomputable def _root_.ec43541_7669_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) ec43541_7669_1_38

@[reducible] noncomputable def _root_.ec43541_7669_1_71 :
    Nat :=
  ec43541_7669_1_29 ec43541_7669_1_0

@[reducible] noncomputable def _root_.ec43541_7669_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_36

@[reducible] noncomputable def _root_.ec43541_7669_1_73 :
    Nat :=
  ec43541_7669_1_26 ec43541_7669_1_11

@[reducible] noncomputable def _root_.ec43541_7669_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_40

@[reducible] noncomputable def _root_.ec43541_7669_1_75 :
    Nat :=
  ec43541_7669_1_49 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_35

@[reducible] noncomputable def _root_.ec43541_7669_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_67

@[reducible] noncomputable def _root_.ec43541_7669_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_67

@[reducible] noncomputable def _root_.ec43541_7669_1_82 :
    Nat :=
  ec43541_7669_1_57 ec43541_7669_1_0

@[reducible] noncomputable def _root_.ec43541_7669_1_83 :
    Nat :=
  Nat.add ec43541_7669_1_59 (nat_lit 0)

@[reducible] noncomputable def _root_.ec43541_7669_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2400) ec43541_7669_1_70

@[reducible] noncomputable def _root_.ec43541_7669_1_88 :
    Nat :=
  ec43541_7669_1_81 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_91 :
    Nat :=
  ec43541_7669_1_51 ec43541_7669_1_0

@[reducible] noncomputable def _root_.ec43541_7669_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_72

@[reducible] noncomputable def _root_.ec43541_7669_1_94 :
    Nat :=
  ec43541_7669_1_78 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_95 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_59

@[reducible] noncomputable def _root_.ec43541_7669_1_96 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_7669_1_69

@[reducible] noncomputable def _root_.ec43541_7669_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_74

@[reducible] noncomputable def _root_.ec43541_7669_1_98 :
    Nat :=
  ec43541_7669_1_50 ec43541_7669_1_9

@[reducible] noncomputable def _root_.ec43541_7669_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_84

@[reducible] noncomputable def _root_.ec43541_7669_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_84

@[reducible] noncomputable def _root_.ec43541_7669_1_104 :
    Nat :=
  ec43541_7669_1_102 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_105 :
    Nat :=
  ec43541_7669_1_51 ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_106 :
    Nat :=
  ec43541_7669_1_81 ec43541_7669_1_5

@[reducible] noncomputable def _root_.ec43541_7669_1_107 :
    Nat :=
  ec43541_7669_1_101 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_108 :
    Nat :=
  Nat.mul (nat_lit 7) ec43541_7669_1_88

@[reducible] noncomputable def _root_.ec43541_7669_1_109 :
    Nat :=
  ec43541_7669_1_49 ec43541_7669_1_17

@[reducible] noncomputable def _root_.ec43541_7669_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_93

@[reducible] noncomputable def _root_.ec43541_7669_1_111 :
    Nat :=
  ec43541_7669_1_57 ec43541_7669_1_15

@[reducible] noncomputable def _root_.ec43541_7669_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_88

@[reducible] noncomputable def _root_.ec43541_7669_1_113 :
    Nat :=
  ec43541_7669_1_78 ec43541_7669_1_5

@[reducible] noncomputable def _root_.ec43541_7669_1_114 :
    Nat :=
  ec43541_7669_1_50 ec43541_7669_1_17

@[reducible] noncomputable def _root_.ec43541_7669_1_115 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_91

@[reducible] noncomputable def _root_.ec43541_7669_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_97

@[reducible] noncomputable def _root_.ec43541_7669_1_117 :
    Nat :=
  ec43541_7669_1_78 ec43541_7669_1_25

@[reducible] noncomputable def _root_.ec43541_7669_1_118 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_107

@[reducible] noncomputable def _root_.ec43541_7669_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_110

@[reducible] noncomputable def _root_.ec43541_7669_1_120 :
    Nat :=
  ec43541_7669_1_102 ec43541_7669_1_13

@[reducible] noncomputable def _root_.ec43541_7669_1_121 :
    Nat :=
  ec43541_7669_1_81 ec43541_7669_1_25

@[reducible] noncomputable def _root_.ec43541_7669_1_122 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_105

@[reducible] noncomputable def _root_.ec43541_7669_1_123 :
    Nat :=
  Nat.mul (nat_lit 70) ec43541_7669_1_107

@[reducible] noncomputable def _root_.ec43541_7669_1_124 :
    Nat :=
  Nat.add ec43541_7669_1_113 (nat_lit 0)

@[reducible] noncomputable def _root_.ec43541_7669_1_125 :
    Nat :=
  ec43541_7669_1_101 ec43541_7669_1_13

@[reducible] noncomputable def _root_.ec43541_7669_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_116

@[reducible] noncomputable def _root_.ec43541_7669_1_127 :
    Nat → Nat :=
  Nat.add ec43541_7669_1_122

@[reducible] noncomputable def _root_.ec43541_7669_1_128 :
    Nat :=
  ec43541_7669_1_8 ec43541_7669_1_112

@[reducible] noncomputable def _root_.ec43541_7669_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_119

@[reducible] noncomputable def _root_.ec43541_7669_1_132 :
    Nat :=
  Nat.mul (nat_lit 10) ec43541_7669_1_117

@[reducible] noncomputable def _root_.ec43541_7669_1_134 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_7669_1_120

@[reducible] noncomputable def _root_.ec43541_7669_1_135 :
    Nat :=
  ec43541_7669_1_102 ec43541_7669_1_16

@[reducible] noncomputable def _root_.ec43541_7669_1_136 :
    Nat :=
  Nat.mul (nat_lit 1) ec43541_7669_1_125

@[reducible] noncomputable def _root_.ec43541_7669_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3476) ec43541_7669_1_126

@[reducible] noncomputable def _root_.ec43541_7669_1_138 :
    Nat :=
  ec43541_7669_1_101 ec43541_7669_1_16

@[reducible] noncomputable def _root_.ec43541_7669_1_139 :
    Nat :=
  ec43541_7669_1_81 ec43541_7669_1_33

@[reducible] noncomputable def _root_.ec43541_7669_1_140 :
    Nat :=
  Nat.mul (nat_lit 1) ec43541_7669_1_121

@[reducible] noncomputable def _root_.ec43541_7669_1_141 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29)) ec43541_7669_1_118

@[reducible] noncomputable def _root_.ec43541_7669_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_137

@[reducible] noncomputable def _root_.ec43541_7669_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_137

@[reducible] noncomputable def _root_.ec43541_7669_1_144 :
    Nat :=
  ec43541_7669_1_12 ec43541_7669_1_124

@[reducible] noncomputable def _root_.ec43541_7669_1_146 :
    Nat :=
  ec43541_7669_1_143 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_147 :
    Nat :=
  Nat.add ec43541_7669_1_62 ec43541_7669_1_71

@[reducible] noncomputable def _root_.ec43541_7669_1_148 :
    Nat :=
  ec43541_7669_1_142 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_131

@[reducible] noncomputable def _root_.ec43541_7669_1_150 :
    Nat :=
  ec43541_7669_1_102 ec43541_7669_1_38

@[reducible] noncomputable def _root_.ec43541_7669_1_152 :
    Nat :=
  ec43541_7669_1_101 ec43541_7669_1_70

@[reducible] noncomputable def _root_.ec43541_7669_1_153 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_1

@[reducible] noncomputable def _root_.ec43541_7669_1_154 :
    Nat :=
  ec43541_7669_1_102 ec43541_7669_1_70

@[reducible] noncomputable def _root_.ec43541_7669_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_149

@[reducible] noncomputable def _root_.ec43541_7669_1_156 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_1

@[reducible] noncomputable def _root_.ec43541_7669_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec43541_7669_1_151

@[reducible] noncomputable def _root_.ec43541_7669_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec43541_7669_1_151

@[reducible] noncomputable def _root_.ec43541_7669_1_159 :
    Nat :=
  Nat.add ec43541_7669_1_60 ec43541_7669_1_109

@[reducible] noncomputable def _root_.ec43541_7669_1_160 :
    Nat :=
  Nat.add ec43541_7669_1_111 ec43541_7669_1_66

@[reducible] noncomputable def _root_.ec43541_7669_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_155

@[reducible] noncomputable def _root_.ec43541_7669_1_162 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_156

@[reducible] noncomputable def _root_.ec43541_7669_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec43541_7669_1_151

@[reducible] noncomputable def _root_.ec43541_7669_1_164 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_20

@[reducible] noncomputable def _root_.ec43541_7669_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec43541_7669_1_151

@[reducible] noncomputable def _root_.ec43541_7669_1_166 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_20

@[reducible] noncomputable def _root_.ec43541_7669_1_167 :
    Nat :=
  Nat.mul (nat_lit 69) ec43541_7669_1_153

@[reducible] noncomputable def _root_.ec43541_7669_1_168 :
    Nat :=
  Nat.add ec43541_7669_1_109 ec43541_7669_1_75

@[reducible] noncomputable def _root_.ec43541_7669_1_171 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_40

@[reducible] noncomputable def _root_.ec43541_7669_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_161

@[reducible] noncomputable def _root_.ec43541_7669_1_173 :
    Nat :=
  Nat.add ec43541_7669_1_82 ec43541_7669_1_111

@[reducible] noncomputable def _root_.ec43541_7669_1_174 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_40

@[reducible] noncomputable def _root_.ec43541_7669_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec43541_7669_1_162

@[reducible] noncomputable def _root_.ec43541_7669_1_176 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_74

@[reducible] noncomputable def _root_.ec43541_7669_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_172

@[reducible] noncomputable def _root_.ec43541_7669_1_178 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_74

@[reducible] noncomputable def _root_.ec43541_7669_1_179 :
    Nat :=
  Nat.add ec43541_7669_1_94 ec43541_7669_1_139

@[reducible] noncomputable def _root_.ec43541_7669_1_180 :
    Nat :=
  Nat.mul (nat_lit 100) ec43541_7669_1_178

@[reducible] noncomputable def _root_.ec43541_7669_1_181 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_97

@[reducible] noncomputable def _root_.ec43541_7669_1_182 :
    Nat :=
  Nat.mul (nat_lit 2) ec43541_7669_1_176

@[reducible] noncomputable def _root_.ec43541_7669_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) ec43541_7669_1_177

@[reducible] noncomputable def _root_.ec43541_7669_1_184 :
    Nat :=
  Nat.mul (nat_lit 1) ec43541_7669_1_178

@[reducible] noncomputable def _root_.ec43541_7669_1_185 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_97

@[reducible] noncomputable def _root_.ec43541_7669_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_7669_1_183

@[reducible] noncomputable def _root_.ec43541_7669_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_7669_1_183

@[reducible] noncomputable def _root_.ec43541_7669_1_188 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_116

@[reducible] noncomputable def _root_.ec43541_7669_1_189 :
    Nat :=
  Nat.add ec43541_7669_1_104 ec43541_7669_1_138

@[reducible] noncomputable def _root_.ec43541_7669_1_190 :
    Nat :=
  ec43541_7669_1_186 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_191 :
    Nat :=
  Nat.add ec43541_7669_1_132 ec43541_7669_1_108

@[reducible] noncomputable def _root_.ec43541_7669_1_192 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_116

@[reducible] noncomputable def _root_.ec43541_7669_1_193 :
    Nat :=
  ec43541_7669_1_187 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_7669_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec43541_7669_1_48 ec43541_7669_1_165

@[reducible] noncomputable def _root_.ec43541_7669_1_195 :
    Nat :=
  ec43541_7669_1_12 ec43541_7669_1_179

@[reducible] noncomputable def _root_.ec43541_7669_1_196 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_3

@[reducible] noncomputable def _root_.ec43541_7669_1_197 :
    Nat :=
  ec43541_7669_1_142 ec43541_7669_1_126

@[reducible] noncomputable def _root_.ec43541_7669_1_198 :
    Nat :=
  Nat.add ec43541_7669_1_134 ec43541_7669_1_123

@[reducible] noncomputable def _root_.ec43541_7669_1_199 :
    Nat :=
  ec43541_7669_1_143 ec43541_7669_1_126

@[reducible] noncomputable def _root_.ec43541_7669_1_200 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_3

@[reducible] noncomputable def _root_.ec43541_7669_1_201 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_7669_1_190

@[reducible] noncomputable def _root_.ec43541_7669_1_202 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_189

@[reducible] noncomputable def _root_.ec43541_7669_1_203 :
    Nat :=
  Nat.add ec43541_7669_1_160 ec43541_7669_1_91

@[reducible] noncomputable def _root_.ec43541_7669_1_204 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_24

@[reducible] noncomputable def _root_.ec43541_7669_1_205 :
    Nat :=
  Nat.add ec43541_7669_1_173 ec43541_7669_1_59

@[reducible] noncomputable def _root_.ec43541_7669_1_206 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_24

@[reducible] noncomputable def _root_.ec43541_7669_1_207 :
    Nat :=
  Nat.add ec43541_7669_1_98 ec43541_7669_1_168

@[reducible] noncomputable def _root_.ec43541_7669_1_208 :
    Nat :=
  ec43541_7669_1_8 ec43541_7669_1_201

@[reducible] noncomputable def _root_.ec43541_7669_1_209 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_36

@[reducible] noncomputable def _root_.ec43541_7669_1_210 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_36

@[reducible] noncomputable def _root_.ec43541_7669_1_213 :
    Nat :=
  Nat.add ec43541_7669_1_154 ec43541_7669_1_138

@[reducible] noncomputable def _root_.ec43541_7669_1_214 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_72

@[reducible] noncomputable def _root_.ec43541_7669_1_215 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_72

@[reducible] noncomputable def _root_.ec43541_7669_1_216 :
    Nat :=
  Nat.add ec43541_7669_1_152 ec43541_7669_1_136

@[reducible] noncomputable def _root_.ec43541_7669_1_217 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_93

@[reducible] noncomputable def _root_.ec43541_7669_1_218 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_93

@[reducible] noncomputable def _root_.ec43541_7669_1_219 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_213

@[reducible] noncomputable def _root_.ec43541_7669_1_220 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_110

@[reducible] noncomputable def _root_.ec43541_7669_1_221 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_110

@[reducible] noncomputable def _root_.ec43541_7669_1_228 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_119

@[reducible] noncomputable def _root_.ec43541_7669_1_229 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_119

@[reducible] noncomputable def _root_.ec43541_7669_1_230 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_131

@[reducible] noncomputable def _root_.ec43541_7669_1_231 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_131

@[reducible] noncomputable def _root_.ec43541_7669_1_232 :
    Nat :=
  Nat.add ec43541_7669_1_95 ec43541_7669_1_203

@[reducible] noncomputable def _root_.ec43541_7669_1_233 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_149

@[reducible] noncomputable def _root_.ec43541_7669_1_234 :
    Nat :=
  Nat.add ec43541_7669_1_146 ec43541_7669_1_182

@[reducible] noncomputable def _root_.ec43541_7669_1_235 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_149

@[reducible] noncomputable def _root_.ec43541_7669_1_236 :
    Nat :=
  Nat.add ec43541_7669_1_195 ec43541_7669_1_128

@[reducible] noncomputable def _root_.ec43541_7669_1_237 :
    Nat :=
  Nat.add ec43541_7669_1_166 ec43541_7669_1_171

@[reducible] noncomputable def _root_.ec43541_7669_1_238 :
    Nat :=
  Nat.add ec43541_7669_1_144 ec43541_7669_1_191

@[reducible] noncomputable def _root_.ec43541_7669_1_239 :
    Nat :=
  ec43541_7669_1_127 ec43541_7669_1_205

@[reducible] noncomputable def _root_.ec43541_7669_1_240 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_155

@[reducible] noncomputable def _root_.ec43541_7669_1_241 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_155

@[reducible] noncomputable def _root_.ec43541_7669_1_242 :
    Nat :=
  Nat.add ec43541_7669_1_198 ec43541_7669_1_141

@[reducible] noncomputable def _root_.ec43541_7669_1_244 :
    Nat :=
  Nat.add ec43541_7669_1_167 ec43541_7669_1_180

@[reducible] noncomputable def _root_.ec43541_7669_1_245 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_161

@[reducible] noncomputable def _root_.ec43541_7669_1_246 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_161

@[reducible] noncomputable def _root_.ec43541_7669_1_247 :
    Nat :=
  Nat.add ec43541_7669_1_188 ec43541_7669_1_164

@[reducible] noncomputable def _root_.ec43541_7669_1_248 :
    Nat :=
  Nat.add ec43541_7669_1_174 ec43541_7669_1_184

@[reducible] noncomputable def _root_.ec43541_7669_1_249 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_172

@[reducible] noncomputable def _root_.ec43541_7669_1_250 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_172

@[reducible] noncomputable def _root_.ec43541_7669_1_252 :
    Nat :=
  ec43541_7669_1_187 ec43541_7669_1_177

@[reducible] noncomputable def _root_.ec43541_7669_1_253 :
    Nat :=
  ec43541_7669_1_186 ec43541_7669_1_177

@[reducible] noncomputable def _root_.ec43541_7669_1_254 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_247

@[reducible] noncomputable def _root_.ec43541_7669_1_255 :
    Nat :=
  Nat.add ec43541_7669_1_150 ec43541_7669_1_216

@[reducible] noncomputable def _root_.ec43541_7669_1_256 :
    Nat :=
  Nat.mul (nat_lit 8) ec43541_7669_1_252

@[reducible] noncomputable def _root_.ec43541_7669_1_257 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_7669_1_253

@[reducible] noncomputable def _root_.ec43541_7669_1_258 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_255

@[reducible] noncomputable def _root_.ec43541_7669_1_259 :
    Nat :=
  Nat.add ec43541_7669_1_192 ec43541_7669_1_197

@[reducible] noncomputable def _root_.ec43541_7669_1_260 :
    Nat :=
  Nat.add ec43541_7669_1_237 ec43541_7669_1_148

@[reducible] noncomputable def _root_.ec43541_7669_1_261 :
    Nat :=
  Nat.add ec43541_7669_1_209 ec43541_7669_1_200

@[reducible] noncomputable def _root_.ec43541_7669_1_262 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_260

@[reducible] noncomputable def _root_.ec43541_7669_1_263 :
    Nat :=
  Nat.add ec43541_7669_1_210 ec43541_7669_1_215

@[reducible] noncomputable def _root_.ec43541_7669_1_264 :
    Nat :=
  Nat.add ec43541_7669_1_234 ec43541_7669_1_181

@[reducible] noncomputable def _root_.ec43541_7669_1_265 :
    Nat :=
  Nat.add ec43541_7669_1_175 ec43541_7669_1_244

@[reducible] noncomputable def _root_.ec43541_7669_1_266 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_264

@[reducible] noncomputable def _root_.ec43541_7669_1_267 :
    Nat :=
  Nat.add ec43541_7669_1_231 ec43541_7669_1_204

@[reducible] noncomputable def _root_.ec43541_7669_1_268 :
    Nat :=
  Nat.add ec43541_7669_1_221 ec43541_7669_1_218

@[reducible] noncomputable def _root_.ec43541_7669_1_269 :
    Nat :=
  Nat.add ec43541_7669_1_217 ec43541_7669_1_229

@[reducible] noncomputable def _root_.ec43541_7669_1_270 :
    Nat :=
  Nat.add ec43541_7669_1_193 ec43541_7669_1_253

@[reducible] noncomputable def _root_.ec43541_7669_1_271 :
    Nat :=
  Nat.add ec43541_7669_1_199 ec43541_7669_1_248

@[reducible] noncomputable def _root_.ec43541_7669_1_272 :
    Nat :=
  Nat.add ec43541_7669_1_196 ec43541_7669_1_253

@[reducible] noncomputable def _root_.ec43541_7669_1_273 :
    Nat :=
  Nat.add ec43541_7669_1_214 ec43541_7669_1_240

@[reducible] noncomputable def _root_.ec43541_7669_1_274 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_271

@[reducible] noncomputable def _root_.ec43541_7669_1_275 :
    Nat :=
  ec43541_7669_1_8 ec43541_7669_1_270

@[reducible] noncomputable def _root_.ec43541_7669_1_276 :
    Nat :=
  Nat.add ec43541_7669_1_185 ec43541_7669_1_259

@[reducible] noncomputable def _root_.ec43541_7669_1_277 :
    Nat :=
  Nat.add ec43541_7669_1_230 ec43541_7669_1_233

@[reducible] noncomputable def _root_.ec43541_7669_1_278 :
    Nat :=
  ec43541_7669_1_7 ec43541_7669_1_276

@[reducible] noncomputable def _root_.ec43541_7669_1_279 :
    Nat :=
  Nat.add ec43541_7669_1_241 ec43541_7669_1_245

@[reducible] noncomputable def _root_.ec43541_7669_1_280 :
    Nat :=
  Nat.add ec43541_7669_1_235 ec43541_7669_1_249

@[reducible] noncomputable def _root_.ec43541_7669_1_281 :
    Nat :=
  Nat.add ec43541_7669_1_219 ec43541_7669_1_258

@[reducible] noncomputable def _root_.ec43541_7669_1_282 :
    Nat :=
  Nat.add ec43541_7669_1_256 ec43541_7669_1_246

@[reducible] noncomputable def _root_.ec43541_7669_1_283 :
    Nat :=
  Nat.add ec43541_7669_1_206 ec43541_7669_1_263

@[reducible] noncomputable def _root_.ec43541_7669_1_284 :
    Nat :=
  Nat.add ec43541_7669_1_250 ec43541_7669_1_257

@[reducible] noncomputable def _root_.ec43541_7669_1_285 :
    Nat :=
  Nat.add ec43541_7669_1_208 ec43541_7669_1_268

@[reducible] noncomputable def _root_.ec43541_7669_1_287 :
    Nat :=
  Nat.add ec43541_7669_1_202 ec43541_7669_1_281

@[reducible] noncomputable def _root_.ec43541_7669_1_288 :
    Nat :=
  Nat.add ec43541_7669_1_254 ec43541_7669_1_266

@[reducible] noncomputable def _root_.ec43541_7669_1_289 :
    Nat :=
  Nat.add ec43541_7669_1_228 ec43541_7669_1_277

@[reducible] noncomputable def _root_.ec43541_7669_1_290 :
    Nat :=
  Nat.add ec43541_7669_1_279 ec43541_7669_1_220

@[reducible] noncomputable def _root_.ec43541_7669_1_291 :
    Nat :=
  Nat.add ec43541_7669_1_261 ec43541_7669_1_273

@[reducible] noncomputable def _root_.ec43541_7669_1_292 :
    Nat :=
  Nat.add ec43541_7669_1_262 ec43541_7669_1_278

@[reducible] noncomputable def _root_.ec43541_7669_1_293 :
    Nat :=
  Nat.add ec43541_7669_1_274 ec43541_7669_1_265

@[reducible] noncomputable def _root_.ec43541_7669_1_294 :
    Nat :=
  Nat.add ec43541_7669_1_269 ec43541_7669_1_283

@[reducible] noncomputable def _root_.ec43541_7669_1_295 :
    Nat :=
  Nat.add ec43541_7669_1_275 ec43541_7669_1_284

@[reducible] noncomputable def _root_.ec43541_7669_1_296 :
    Nat :=
  Nat.add ec43541_7669_1_272 ec43541_7669_1_285

@[reducible] noncomputable def _root_.ec43541_7669_1_297 :
    Nat :=
  Nat.add ec43541_7669_1_289 ec43541_7669_1_267

@[reducible] noncomputable def _root_.ec43541_7669_1_298 :
    Nat :=
  Nat.add ec43541_7669_1_290 ec43541_7669_1_280

@[reducible] noncomputable def _root_.ec43541_7669_1_299 :
    Nat :=
  Nat.add ec43541_7669_1_292 ec43541_7669_1_288

@[reducible] noncomputable def _root_.ec43541_7669_1_300 :
    Nat :=
  Nat.add ec43541_7669_1_282 ec43541_7669_1_294

@[reducible] noncomputable def _root_.ec43541_7669_1_301 :
    Nat :=
  Nat.add ec43541_7669_1_291 ec43541_7669_1_298

@[reducible] noncomputable def _root_.ec43541_7669_1_302 :
    Nat :=
  Nat.add ec43541_7669_1_297 ec43541_7669_1_295

@[reducible] noncomputable def _root_.ec43541_7669_1_303 :
    Nat :=
  Nat.add ec43541_7669_1_296 ec43541_7669_1_301

@[reducible] noncomputable def _root_.ec43541_7669_1_304 :
    Nat :=
  Nat.add ec43541_7669_1_300 ec43541_7669_1_302

/-! ## Quotient -/

variable [Finite ι]

@[reducible] noncomputable def _root_.ec43541_9219_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec43541_9219_1_0

@[reducible] noncomputable def _root_.ec43541_9219_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_5

@[reducible] noncomputable def _root_.ec43541_9219_1_11 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9219_1_7

@[reducible] noncomputable def _root_.ec43541_9219_1_12 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9219_1_7

@[reducible] noncomputable def _root_.ec43541_9219_1_14 :
    Nat :=
  ec43541_9219_1_12 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_16 :
    Nat :=
  ec43541_9219_1_11 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_8

@[reducible] noncomputable def _root_.ec43541_9219_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9219_1_15

@[reducible] noncomputable def _root_.ec43541_9219_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9219_1_15

@[reducible] noncomputable def _root_.ec43541_9219_1_24 :
    Nat :=
  ec43541_9219_1_19 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_25 :
    Nat :=
  ec43541_9219_1_21 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_29 :
    Nat :=
  ec43541_9219_1_12 ec43541_9219_1_0

@[reducible] noncomputable def _root_.ec43541_9219_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_17

@[reducible] noncomputable def _root_.ec43541_9219_1_31 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9219_1_14

@[reducible] noncomputable def _root_.ec43541_9219_1_35 :
    Nat :=
  ec43541_9219_1_19 ec43541_9219_1_1

@[reducible] noncomputable def _root_.ec43541_9219_1_36 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9219_1_25

@[reducible] noncomputable def _root_.ec43541_9219_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_30

@[reducible] noncomputable def _root_.ec43541_9219_1_38 :
    Nat :=
  ec43541_9219_1_21 ec43541_9219_1_1

@[reducible] noncomputable def _root_.ec43541_9219_1_39 :
    Nat :=
  Nat.add ec43541_9219_1_25 (nat_lit 0)

@[reducible] noncomputable def _root_.ec43541_9219_1_41 :
    Nat :=
  ec43541_9219_1_19 ec43541_9219_1_9

@[reducible] noncomputable def _root_.ec43541_9219_1_42 :
    Nat :=
  ec43541_9219_1_21 ec43541_9219_1_9

@[reducible] noncomputable def _root_.ec43541_9219_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_37

@[reducible] noncomputable def _root_.ec43541_9219_1_44 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9219_1_38

@[reducible] noncomputable def _root_.ec43541_9219_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_43

@[reducible] noncomputable def _root_.ec43541_9219_1_46 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9219_1_42

@[reducible] noncomputable def _root_.ec43541_9219_1_47 :
    Nat :=
  Nat.add ec43541_9219_1_16 ec43541_9219_1_29

@[reducible] noncomputable def _root_.ec43541_9219_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_45

@[reducible] noncomputable def _root_.ec43541_9219_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec43541_9219_1_48

@[reducible] noncomputable def _root_.ec43541_9219_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9219_1_49

@[reducible] noncomputable def _root_.ec43541_9219_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9219_1_49

@[reducible] noncomputable def _root_.ec43541_9219_1_52 :
    Nat :=
  ec43541_9219_1_50 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_53 :
    Nat :=
  ec43541_9219_1_51 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9219_1_54 :
    Nat :=
  Nat.add ec43541_9219_1_35 ec43541_9219_1_24

@[reducible] noncomputable def _root_.ec43541_9219_1_55 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_5

@[reducible] noncomputable def _root_.ec43541_9219_1_56 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_5

@[reducible] noncomputable def _root_.ec43541_9219_1_57 :
    Nat :=
  Nat.add ec43541_9219_1_41 ec43541_9219_1_24

@[reducible] noncomputable def _root_.ec43541_9219_1_59 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_8

@[reducible] noncomputable def _root_.ec43541_9219_1_60 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_8

@[reducible] noncomputable def _root_.ec43541_9219_1_61 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_17

@[reducible] noncomputable def _root_.ec43541_9219_1_62 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_17

@[reducible] noncomputable def _root_.ec43541_9219_1_63 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9219_1_59

@[reducible] noncomputable def _root_.ec43541_9219_1_64 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_30

@[reducible] noncomputable def _root_.ec43541_9219_1_65 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_30

@[reducible] noncomputable def _root_.ec43541_9219_1_66 :
    Nat :=
  ec43541_9219_1_2 ec43541_9219_1_63

@[reducible] noncomputable def _root_.ec43541_9219_1_67 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_37

@[reducible] noncomputable def _root_.ec43541_9219_1_68 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_37

@[reducible] noncomputable def _root_.ec43541_9219_1_69 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_43

@[reducible] noncomputable def _root_.ec43541_9219_1_71 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_43

@[reducible] noncomputable def _root_.ec43541_9219_1_72 :
    Nat :=
  Nat.add ec43541_9219_1_54 ec43541_9219_1_42

@[reducible] noncomputable def _root_.ec43541_9219_1_73 :
    Nat :=
  Nat.add ec43541_9219_1_57 ec43541_9219_1_38

@[reducible] noncomputable def _root_.ec43541_9219_1_74 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_45

@[reducible] noncomputable def _root_.ec43541_9219_1_75 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_45

@[reducible] noncomputable def _root_.ec43541_9219_1_76 :
    Nat :=
  ec43541_9219_1_51 ec43541_9219_1_48

@[reducible] noncomputable def _root_.ec43541_9219_1_77 :
    Nat :=
  ec43541_9219_1_50 ec43541_9219_1_48

@[reducible] noncomputable def _root_.ec43541_9219_1_78 :
    Nat → Nat :=
  Nat.add ec43541_9219_1_76

@[reducible] noncomputable def _root_.ec43541_9219_1_79 :
    Nat :=
  Nat.add ec43541_9219_1_36 ec43541_9219_1_73

@[reducible] noncomputable def _root_.ec43541_9219_1_80 :
    Nat :=
  Nat.add ec43541_9219_1_68 ec43541_9219_1_56

@[reducible] noncomputable def _root_.ec43541_9219_1_81 :
    Nat :=
  ec43541_9219_1_78 ec43541_9219_1_53

@[reducible] noncomputable def _root_.ec43541_9219_1_82 :
    Nat :=
  Nat.add ec43541_9219_1_65 ec43541_9219_1_67

@[reducible] noncomputable def _root_.ec43541_9219_1_83 :
    Nat :=
  ec43541_9219_1_78 ec43541_9219_1_55

@[reducible] noncomputable def _root_.ec43541_9219_1_84 :
    Nat :=
  Nat.add ec43541_9219_1_60 ec43541_9219_1_77

@[reducible] noncomputable def _root_.ec43541_9219_1_85 :
    Nat :=
  Nat.add ec43541_9219_1_69 ec43541_9219_1_64

@[reducible] noncomputable def _root_.ec43541_9219_1_86 :
    Nat :=
  Nat.add ec43541_9219_1_62 ec43541_9219_1_74

@[reducible] noncomputable def _root_.ec43541_9219_1_87 :
    Nat :=
  ec43541_9219_1_2 ec43541_9219_1_84

@[reducible] noncomputable def _root_.ec43541_9219_1_88 :
    Nat :=
  Nat.add ec43541_9219_1_75 ec43541_9219_1_71

@[reducible] noncomputable def _root_.ec43541_9219_1_89 :
    Nat :=
  Nat.add ec43541_9219_1_83 ec43541_9219_1_52

@[reducible] noncomputable def _root_.ec43541_9219_1_90 :
    Nat :=
  Nat.add ec43541_9219_1_81 ec43541_9219_1_61

@[reducible] noncomputable def _root_.ec43541_9219_1_91 :
    Nat :=
  Nat.add ec43541_9219_1_85 ec43541_9219_1_66

@[reducible] noncomputable def _root_.ec43541_9219_1_92 :
    Nat :=
  Nat.add ec43541_9219_1_82 ec43541_9219_1_80

@[reducible] noncomputable def _root_.ec43541_9219_1_93 :
    Nat :=
  Nat.add ec43541_9219_1_88 ec43541_9219_1_86

@[reducible] noncomputable def _root_.ec43541_9219_1_94 :
    Nat :=
  Nat.add ec43541_9219_1_90 ec43541_9219_1_87

@[reducible] noncomputable def _root_.ec43541_9219_1_95 :
    Nat :=
  Nat.add ec43541_9219_1_91 ec43541_9219_1_93

@[reducible] noncomputable def _root_.ec43541_9219_1_96 :
    Nat :=
  Nat.add ec43541_9219_1_89 ec43541_9219_1_94

@[reducible] noncomputable def _root_.ec43541_9219_1_97 :
    Nat :=
  Nat.add ec43541_9219_1_92 ec43541_9219_1_96

@[reducible] noncomputable def _root_.ec43541_9919_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_9919_1_3

@[reducible] noncomputable def _root_.ec43541_9919_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_14

@[reducible] noncomputable def _root_.ec43541_9919_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec43541_9919_1_1

@[reducible] noncomputable def _root_.ec43541_9919_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec43541_9919_1_13

@[reducible] noncomputable def _root_.ec43541_9919_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_33

@[reducible] noncomputable def _root_.ec43541_9919_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_32

@[reducible] noncomputable def _root_.ec43541_9919_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_32

@[reducible] noncomputable def _root_.ec43541_9919_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_28

@[reducible] noncomputable def _root_.ec43541_9919_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_33

@[reducible] noncomputable def _root_.ec43541_9919_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_23

@[reducible] noncomputable def _root_.ec43541_9919_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_23

@[reducible] noncomputable def _root_.ec43541_9919_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_28

@[reducible] noncomputable def _root_.ec43541_9919_1_49 :
    Nat :=
  ec43541_9919_1_46 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_27

@[reducible] noncomputable def _root_.ec43541_9919_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec43541_9919_1_29

@[reducible] noncomputable def _root_.ec43541_9919_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec43541_9919_1_31

@[reducible] noncomputable def _root_.ec43541_9919_1_56 :
    Nat :=
  ec43541_9919_1_45 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_9919_1_25

@[reducible] noncomputable def _root_.ec43541_9919_1_63 :
    Nat :=
  ec43541_9919_1_43 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_65 :
    Nat :=
  ec43541_9919_1_41 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_9919_1_32

@[reducible] noncomputable def _root_.ec43541_9919_1_69 :
    Nat :=
  ec43541_9919_1_37 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_73 :
    Nat :=
  ec43541_9919_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_67

@[reducible] noncomputable def _root_.ec43541_9919_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_67

@[reducible] noncomputable def _root_.ec43541_9919_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_70

@[reducible] noncomputable def _root_.ec43541_9919_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_51

@[reducible] noncomputable def _root_.ec43541_9919_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_54

@[reducible] noncomputable def _root_.ec43541_9919_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_54

@[reducible] noncomputable def _root_.ec43541_9919_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_51

@[reducible] noncomputable def _root_.ec43541_9919_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_70

@[reducible] noncomputable def _root_.ec43541_9919_1_92 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_65

@[reducible] noncomputable def _root_.ec43541_9919_1_93 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_56

@[reducible] noncomputable def _root_.ec43541_9919_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_50

@[reducible] noncomputable def _root_.ec43541_9919_1_99 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_73

@[reducible] noncomputable def _root_.ec43541_9919_1_100 :
    Nat :=
  ec43541_9919_1_37 ec43541_9919_1_17

@[reducible] noncomputable def _root_.ec43541_9919_1_102 :
    Nat :=
  ec43541_9919_1_40 ec43541_9919_1_1

@[reducible] noncomputable def _root_.ec43541_9919_1_103 :
    Nat :=
  ec43541_9919_1_41 ec43541_9919_1_17

@[reducible] noncomputable def _root_.ec43541_9919_1_104 :
    Nat :=
  ec43541_9919_1_76 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_105 :
    Nat :=
  Nat.mul (nat_lit 64) ec43541_9919_1_49

@[reducible] noncomputable def _root_.ec43541_9919_1_106 :
    Nat :=
  ec43541_9919_1_38 ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_108 :
    Nat :=
  ec43541_9919_1_39 ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_109 :
    Nat :=
  ec43541_9919_1_83 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_110 :
    Nat :=
  ec43541_9919_1_78 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec43541_9919_1_55

@[reducible] noncomputable def _root_.ec43541_9919_1_112 :
    Nat :=
  Nat.mul (nat_lit 8) ec43541_9919_1_69

@[reducible] noncomputable def _root_.ec43541_9919_1_113 :
    Nat :=
  ec43541_9919_1_82 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_9919_1_58

@[reducible] noncomputable def _root_.ec43541_9919_1_116 :
    Nat :=
  ec43541_9919_1_84 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_117 :
    Nat :=
  ec43541_9919_1_77 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_118 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_9919_1_63

@[reducible] noncomputable def _root_.ec43541_9919_1_120 :
    Nat :=
  ec43541_9919_1_45 ec43541_9919_1_11

@[reducible] noncomputable def _root_.ec43541_9919_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_111

@[reducible] noncomputable def _root_.ec43541_9919_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_114

@[reducible] noncomputable def _root_.ec43541_9919_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_9919_1_114

@[reducible] noncomputable def _root_.ec43541_9919_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_9919_1_111

@[reducible] noncomputable def _root_.ec43541_9919_1_127 :
    Nat :=
  Nat.mul (nat_lit 8) ec43541_9919_1_100

@[reducible] noncomputable def _root_.ec43541_9919_1_128 :
    Nat :=
  ec43541_9919_1_126 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_129 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_116

@[reducible] noncomputable def _root_.ec43541_9919_1_131 :
    Nat :=
  ec43541_9919_1_122 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_106

@[reducible] noncomputable def _root_.ec43541_9919_1_134 :
    Nat :=
  ec43541_9919_1_82 ec43541_9919_1_13

@[reducible] noncomputable def _root_.ec43541_9919_1_135 :
    Nat :=
  ec43541_9919_1_124 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_136 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_103

@[reducible] noncomputable def _root_.ec43541_9919_1_137 :
    Nat :=
  ec43541_9919_1_84 ec43541_9919_1_15

@[reducible] noncomputable def _root_.ec43541_9919_1_138 :
    Nat :=
  ec43541_9919_1_76 ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_139 :
    Nat :=
  ec43541_9919_1_77 ec43541_9919_1_18

@[reducible] noncomputable def _root_.ec43541_9919_1_140 :
    Nat :=
  ec43541_9919_1_75 ec43541_9919_1_16

@[reducible] noncomputable def _root_.ec43541_9919_1_141 :
    Nat :=
  ec43541_9919_1_121 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_142 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_108

@[reducible] noncomputable def _root_.ec43541_9919_1_143 :
    Nat :=
  ec43541_9919_1_78 ec43541_9919_1_15

@[reducible] noncomputable def _root_.ec43541_9919_1_145 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_9919_1_113

@[reducible] noncomputable def _root_.ec43541_9919_1_146 :
    Nat :=
  Nat.mul (nat_lit 8) ec43541_9919_1_109

@[reducible] noncomputable def _root_.ec43541_9919_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec43541_9919_1_97

@[reducible] noncomputable def _root_.ec43541_9919_1_149 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_9919_1_113

@[reducible] noncomputable def _root_.ec43541_9919_1_151 :
    Nat :=
  ec43541_9919_1_88 ec43541_9919_1_18

@[reducible] noncomputable def _root_.ec43541_9919_1_153 :
    Nat → Nat :=
  Nat.add ec43541_9919_1_129

@[reducible] noncomputable def _root_.ec43541_9919_1_154 :
    Nat :=
  ec43541_9919_1_6 ec43541_9919_1_92

@[reducible] noncomputable def _root_.ec43541_9919_1_155 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec43541_9919_1_99

@[reducible] noncomputable def _root_.ec43541_9919_1_156 :
    Nat :=
  ec43541_9919_1_8 ec43541_9919_1_93

@[reducible] noncomputable def _root_.ec43541_9919_1_157 :
    Nat :=
  ec43541_9919_1_84 ec43541_9919_1_26

@[reducible] noncomputable def _root_.ec43541_9919_1_158 :
    Nat :=
  ec43541_9919_1_75 ec43541_9919_1_32

@[reducible] noncomputable def _root_.ec43541_9919_1_159 :
    Nat :=
  ec43541_9919_1_126 ec43541_9919_1_2

@[reducible] noncomputable def _root_.ec43541_9919_1_160 :
    Nat :=
  ec43541_9919_1_122 ec43541_9919_1_3

@[reducible] noncomputable def _root_.ec43541_9919_1_161 :
    Nat :=
  ec43541_9919_1_124 ec43541_9919_1_3

@[reducible] noncomputable def _root_.ec43541_9919_1_162 :
    Nat :=
  ec43541_9919_1_88 ec43541_9919_1_30

@[reducible] noncomputable def _root_.ec43541_9919_1_163 :
    Nat :=
  ec43541_9919_1_83 ec43541_9919_1_29

@[reducible] noncomputable def _root_.ec43541_9919_1_164 :
    Nat :=
  ec43541_9919_1_78 ec43541_9919_1_26

@[reducible] noncomputable def _root_.ec43541_9919_1_165 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_9919_1_141

@[reducible] noncomputable def _root_.ec43541_9919_1_166 :
    Nat :=
  ec43541_9919_1_121 ec43541_9919_1_2

@[reducible] noncomputable def _root_.ec43541_10035_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_0

@[reducible] noncomputable def _root_.ec43541_10035_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_10035_1_6

@[reducible] noncomputable def _root_.ec43541_10035_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec43541_10035_1_4

@[reducible] noncomputable def _root_.ec43541_10035_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_10035_1_3

@[reducible] noncomputable def _root_.ec43541_10035_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec43541_10035_1_2

@[reducible] noncomputable def _root_.ec43541_10035_1_13 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_10035_1_11

@[reducible] noncomputable def _root_.ec43541_10035_1_14 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_10035_1_11

@[reducible] noncomputable def _root_.ec43541_10035_1_15 :
    Nat :=
  ec43541_10035_1_13 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_7

@[reducible] noncomputable def _root_.ec43541_10035_1_17 :
    Nat :=
  ec43541_10035_1_14 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec43541_10035_1_10

@[reducible] noncomputable def _root_.ec43541_10035_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_10035_1_8

@[reducible] noncomputable def _root_.ec43541_10035_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec43541_10035_1_9

@[reducible] noncomputable def _root_.ec43541_10035_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_10035_1_22

@[reducible] noncomputable def _root_.ec43541_10035_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_10035_1_19

@[reducible] noncomputable def _root_.ec43541_10035_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_10035_1_19

@[reducible] noncomputable def _root_.ec43541_10035_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_10035_1_22

@[reducible] noncomputable def _root_.ec43541_10035_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_16

@[reducible] noncomputable def _root_.ec43541_10035_1_30 :
    Nat :=
  ec43541_10035_1_14 ec43541_10035_1_2

@[reducible] noncomputable def _root_.ec43541_10035_1_31 :
    Nat :=
  ec43541_10035_1_27 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_32 :
    Nat :=
  ec43541_10035_1_28 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec43541_10035_1_20

@[reducible] noncomputable def _root_.ec43541_10035_1_34 :
    Nat :=
  Nat.mul (nat_lit 3) ec43541_10035_1_15

@[reducible] noncomputable def _root_.ec43541_10035_1_35 :
    Nat :=
  ec43541_10035_1_25 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_36 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_10035_1_17

@[reducible] noncomputable def _root_.ec43541_10035_1_37 :
    Nat :=
  ec43541_10035_1_23 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_10035_1_33

@[reducible] noncomputable def _root_.ec43541_10035_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_10035_1_33

@[reducible] noncomputable def _root_.ec43541_10035_1_40 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_10035_1_31

@[reducible] noncomputable def _root_.ec43541_10035_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_29

@[reducible] noncomputable def _root_.ec43541_10035_1_45 :
    Nat :=
  ec43541_10035_1_23 ec43541_10035_1_4

@[reducible] noncomputable def _root_.ec43541_10035_1_46 :
    Nat :=
  ec43541_10035_1_38 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_48 :
    Nat :=
  ec43541_10035_1_25 ec43541_10035_1_3

@[reducible] noncomputable def _root_.ec43541_10035_1_49 :
    Nat :=
  ec43541_10035_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_50 :
    Nat :=
  ec43541_10035_1_28 ec43541_10035_1_4

@[reducible] noncomputable def _root_.ec43541_10035_1_52 :
    Nat :=
  ec43541_10035_1_1 ec43541_10035_1_36

@[reducible] noncomputable def _root_.ec43541_10035_1_53 :
    Nat :=
  ec43541_10035_1_27 ec43541_10035_1_10

@[reducible] noncomputable def _root_.ec43541_10035_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_44

@[reducible] noncomputable def _root_.ec43541_10035_1_55 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_10035_1_50

@[reducible] noncomputable def _root_.ec43541_10035_1_56 :
    Nat :=
  ec43541_10035_1_23 ec43541_10035_1_9

@[reducible] noncomputable def _root_.ec43541_10035_1_57 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_10035_1_49

@[reducible] noncomputable def _root_.ec43541_10035_1_58 :
    Nat :=
  ec43541_10035_1_25 ec43541_10035_1_10

@[reducible] noncomputable def _root_.ec43541_10035_1_59 :
    Nat :=
  ec43541_10035_1_38 ec43541_10035_1_6

@[reducible] noncomputable def _root_.ec43541_10035_1_60 :
    Nat :=
  ec43541_10035_1_38 ec43541_10035_1_8

@[reducible] noncomputable def _root_.ec43541_10035_1_61 :
    Nat :=
  ec43541_10035_1_39 ec43541_10035_1_8

@[reducible] noncomputable def _root_.ec43541_10035_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_54

@[reducible] noncomputable def _root_.ec43541_10035_1_63 :
    Nat :=
  ec43541_10035_1_39 ec43541_10035_1_20

@[reducible] noncomputable def _root_.ec43541_10035_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_10035_1_60

@[reducible] noncomputable def _root_.ec43541_10035_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec43541_10035_1_62

@[reducible] noncomputable def _root_.ec43541_10035_1_66 :
    Nat :=
  ec43541_10035_1_38 ec43541_10035_1_20

@[reducible] noncomputable def _root_.ec43541_10035_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec43541_10035_1_65

@[reducible] noncomputable def _root_.ec43541_10035_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec43541_10035_1_65

@[reducible] noncomputable def _root_.ec43541_10035_1_69 :
    Nat :=
  Nat.add ec43541_10035_1_34 ec43541_10035_1_30

@[reducible] noncomputable def _root_.ec43541_10035_1_70 :
    Nat :=
  ec43541_10035_1_68 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_72 :
    Nat :=
  ec43541_10035_1_67 (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_10035_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec43541_10035_1_72

@[reducible] noncomputable def _root_.ec43541_10035_1_74 :
    Nat :=
  Nat.add ec43541_10035_1_32 ec43541_10035_1_45

@[reducible] noncomputable def _root_.ec43541_10035_1_75 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_0

@[reducible] noncomputable def _root_.ec43541_10035_1_76 :
    Nat :=
  Nat.add ec43541_10035_1_48 ec43541_10035_1_35

@[reducible] noncomputable def _root_.ec43541_10035_1_77 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_0

@[reducible] noncomputable def _root_.ec43541_10035_1_78 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_7

@[reducible] noncomputable def _root_.ec43541_10035_1_79 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_7

@[reducible] noncomputable def _root_.ec43541_10035_1_80 :
    Nat :=
  Nat.mul (nat_lit 4) ec43541_10035_1_77

@[reducible] noncomputable def _root_.ec43541_10035_1_81 :
    Nat :=
  ec43541_10035_1_5 ec43541_10035_1_74

@[reducible] noncomputable def _root_.ec43541_10035_1_82 :
    Nat :=
  ec43541_10035_1_1 ec43541_10035_1_73

@[reducible] noncomputable def _root_.ec43541_10035_1_83 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_16

@[reducible] noncomputable def _root_.ec43541_10035_1_84 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_16

@[reducible] noncomputable def _root_.ec43541_10035_1_85 :
    Nat :=
  Nat.add ec43541_10035_1_40 ec43541_10035_1_58

@[reducible] noncomputable def _root_.ec43541_10035_1_86 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_29

@[reducible] noncomputable def _root_.ec43541_10035_1_87 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_29

@[reducible] noncomputable def _root_.ec43541_10035_1_88 :
    Nat :=
  Nat.add ec43541_10035_1_55 ec43541_10035_1_56

@[reducible] noncomputable def _root_.ec43541_10035_1_89 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_44

@[reducible] noncomputable def _root_.ec43541_10035_1_90 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_44

@[reducible] noncomputable def _root_.ec43541_10035_1_91 :
    Nat :=
  Nat.add ec43541_10035_1_57 ec43541_10035_1_66

@[reducible] noncomputable def _root_.ec43541_10035_1_92 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_54

@[reducible] noncomputable def _root_.ec43541_10035_1_93 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_54

@[reducible] noncomputable def _root_.ec43541_10035_1_94 :
    Nat :=
  Nat.add ec43541_10035_1_61 ec43541_10035_1_63

@[reducible] noncomputable def _root_.ec43541_10035_1_95 :
    Nat :=
  ec43541_10035_1_68 ec43541_10035_1_62

@[reducible] noncomputable def _root_.ec43541_10035_1_96 :
    Nat :=
  ec43541_10035_1_67 ec43541_10035_1_62

@[reducible] noncomputable def _root_.ec43541_10035_1_97 :
    Nat :=
  Nat.add ec43541_10035_1_53 ec43541_10035_1_76

@[reducible] noncomputable def _root_.ec43541_10035_1_98 :
    Nat :=
  Nat.add ec43541_10035_1_70 ec43541_10035_1_75

@[reducible] noncomputable def _root_.ec43541_10035_1_99 :
    Nat :=
  Nat.add ec43541_10035_1_78 ec43541_10035_1_72

@[reducible] noncomputable def _root_.ec43541_10035_1_100 :
    Nat :=
  ec43541_10035_1_5 ec43541_10035_1_98

@[reducible] noncomputable def _root_.ec43541_10035_1_101 :
    Nat :=
  Nat.add ec43541_10035_1_94 ec43541_10035_1_59

@[reducible] noncomputable def _root_.ec43541_10035_1_102 :
    Nat :=
  Nat.add ec43541_10035_1_83 ec43541_10035_1_87

@[reducible] noncomputable def _root_.ec43541_10035_1_103 :
    Nat :=
  Nat.add ec43541_10035_1_79 ec43541_10035_1_92

@[reducible] noncomputable def _root_.ec43541_10035_1_104 :
    Nat :=
  Nat.add ec43541_10035_1_80 ec43541_10035_1_96

@[reducible] noncomputable def _root_.ec43541_10035_1_105 :
    Nat :=
  Nat.add ec43541_10035_1_86 ec43541_10035_1_89

@[reducible] noncomputable def _root_.ec43541_10035_1_106 :
    Nat :=
  Nat.add ec43541_10035_1_93 ec43541_10035_1_95

@[reducible] noncomputable def _root_.ec43541_10035_1_107 :
    Nat :=
  Nat.add ec43541_10035_1_100 ec43541_10035_1_82

@[reducible] noncomputable def _root_.ec43541_10035_1_108 :
    Nat :=
  Nat.add ec43541_10035_1_90 ec43541_10035_1_99

@[reducible] noncomputable def _root_.ec43541_10035_1_109 :
    Nat :=
  Nat.add ec43541_10035_1_91 ec43541_10035_1_101

@[reducible] noncomputable def _root_.ec43541_10035_1_110 :
    Nat :=
  Nat.add ec43541_10035_1_106 ec43541_10035_1_84

@[reducible] noncomputable def _root_.ec43541_10035_1_111 :
    Nat :=
  Nat.add ec43541_10035_1_102 ec43541_10035_1_105

@[reducible] noncomputable def _root_.ec43541_10035_1_112 :
    Nat :=
  Nat.add ec43541_10035_1_104 ec43541_10035_1_103

@[reducible] noncomputable def _root_.ec43541_10035_1_113 :
    Nat :=
  Nat.add ec43541_10035_1_108 ec43541_10035_1_110

@[reducible] noncomputable def _root_.ec43541_10035_1_114 :
    Nat :=
  Nat.add ec43541_10035_1_107 ec43541_10035_1_111

@[reducible] noncomputable def _root_.ec43541_10035_1_115 :
    Nat :=
  Nat.add ec43541_10035_1_113 ec43541_10035_1_112

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec98938_5534_1_29 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_5534_1_25 s)

@[reducible] noncomputable def ec98938_5534_1_30 :
    Nat :=
  ec98938_5534_1_24 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_51 :
    Nat :=
  ec98938_5534_1_42 (nat_lit 1)

@[reducible] noncomputable def ec98938_5534_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_71

@[reducible] noncomputable def ec98938_5534_1_94 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_5534_1_83

@[reducible] noncomputable def ec98938_5534_1_214 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_82

@[reducible] noncomputable def ec98938_5534_1_215 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_82

@[reducible] noncomputable def ec98938_5534_1_216 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_5534_1_215

@[reducible] noncomputable def ec98938_5534_1_217 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_93

@[reducible] noncomputable def ec98938_5534_1_218 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_93

@[reducible] noncomputable def ec98938_5534_1_219 :
    Nat :=
  Nat.mul (nat_lit 2) ec98938_5534_1_214

@[reducible] noncomputable def ec98938_5534_1_221 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_96

@[reducible] noncomputable def ec98938_5534_1_222 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_96

@[reducible] noncomputable def ec98938_5534_1_223 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_5534_1_37 (ec98938_5534_1_206 s)

@[reducible] noncomputable def ec98938_5534_1_228 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_102

@[reducible] noncomputable def ec98938_5534_1_229 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_102

@[reducible] noncomputable def ec98938_5534_1_232 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_104

@[reducible] noncomputable def ec98938_5534_1_233 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_104

@[reducible] noncomputable def ec98938_5534_1_235 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_106

@[reducible] noncomputable def ec98938_5534_1_236 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_106

@[reducible] noncomputable def ec98938_5534_1_237 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_111

@[reducible] noncomputable def ec98938_5534_1_238 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_111

@[reducible] noncomputable def ec98938_5534_1_240 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_115

@[reducible] noncomputable def ec98938_5534_1_241 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_115

@[reducible] noncomputable def ec98938_5534_1_242 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_120

@[reducible] noncomputable def ec98938_5534_1_243 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_120

@[reducible] noncomputable def ec98938_5534_1_244 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_125

@[reducible] noncomputable def ec98938_5534_1_245 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_125

@[reducible] noncomputable def ec98938_5534_1_246 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_128

@[reducible] noncomputable def ec98938_5534_1_247 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_128

@[reducible] noncomputable def ec98938_5534_1_248 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_138

@[reducible] noncomputable def ec98938_5534_1_249 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_138

@[reducible] noncomputable def ec98938_5534_1_250 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_141

@[reducible] noncomputable def ec98938_5534_1_251 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_141

@[reducible] noncomputable def ec98938_5534_1_252 :
    Nat :=
  Nat.mul (nat_lit 65536) ec98938_5534_1_249

@[reducible] noncomputable def ec98938_5534_1_254 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_146

@[reducible] noncomputable def ec98938_5534_1_255 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_146

@[reducible] noncomputable def ec98938_5534_1_256 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_60) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R)

@[reducible] noncomputable def ec98938_5534_1_257 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_150

@[reducible] noncomputable def ec98938_5534_1_258 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_150

@[reducible] noncomputable def ec98938_5534_1_259 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_154

@[reducible] noncomputable def ec98938_5534_1_260 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_154

@[reducible] noncomputable def ec98938_5534_1_261 :
    Nat :=
  ec98938_5534_1_171 ec98938_5534_1_163

@[reducible] noncomputable def ec98938_5534_1_262 :
    Nat :=
  ec98938_5534_1_172 ec98938_5534_1_163

@[reducible] noncomputable def ec98938_5534_1_263 :
    Nat :=
  Nat.add ec98938_5534_1_179 ec98938_5534_1_200

@[reducible] noncomputable def ec98938_5534_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8519519)) ec98938_5534_1_263

@[reducible] noncomputable def ec98938_5534_1_266 :
    Nat :=
  Nat.add ec98938_5534_1_188 ec98938_5534_1_211

@[reducible] noncomputable def ec98938_5534_1_268 :
    Nat :=
  Nat.add ec98938_5534_1_208 ec98938_5534_1_198

@[reducible] noncomputable def ec98938_5534_1_270 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec98938_5534_1_268

@[reducible] noncomputable def ec98938_5534_1_271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec98938_5534_1_266

@[reducible] noncomputable def ec98938_5534_1_272 :
    Nat :=
  Nat.add ec98938_5534_1_212 ec98938_5534_1_209

@[reducible] noncomputable def ec98938_5534_1_273 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_272

@[reducible] noncomputable def ec98938_5534_1_275 :
    Nat :=
  Nat.add ec98938_5534_1_241 ec98938_5534_1_183

@[reducible] noncomputable def ec98938_5534_1_276 :
    Nat :=
  Nat.add ec98938_5534_1_221 ec98938_5534_1_217

@[reducible] noncomputable def ec98938_5534_1_277 :
    Nat :=
  Nat.add ec98938_5534_1_218 ec98938_5534_1_228

@[reducible] noncomputable def ec98938_5534_1_278 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_276

@[reducible] noncomputable def ec98938_5534_1_279 :
    Nat :=
  Nat.add ec98938_5534_1_210 ec98938_5534_1_241

@[reducible] noncomputable def ec98938_5534_1_280 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_277

@[reducible] noncomputable def ec98938_5534_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 307194)) ec98938_5534_1_279

@[reducible] noncomputable def ec98938_5534_1_283 :
    Nat :=
  Nat.add ec98938_5534_1_216 ec98938_5534_1_241

@[reducible] noncomputable def ec98938_5534_1_284 :
    Nat :=
  Nat.add ec98938_5534_1_192 ec98938_5534_1_255

@[reducible] noncomputable def ec98938_5534_1_285 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_74) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R)

@[reducible] noncomputable def ec98938_5534_1_286 :
    Nat :=
  Nat.add ec98938_5534_1_233 ec98938_5534_1_236

@[reducible] noncomputable def ec98938_5534_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20479)) ec98938_5534_1_283

@[reducible] noncomputable def ec98938_5534_1_288 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_284

@[reducible] noncomputable def ec98938_5534_1_291 :
    Nat :=
  Nat.add ec98938_5534_1_232 ec98938_5534_1_243

@[reducible] noncomputable def ec98938_5534_1_292 :
    Nat :=
  Nat.add ec98938_5534_1_238 ec98938_5534_1_240

@[reducible] noncomputable def ec98938_5534_1_293 :
    Nat :=
  Nat.add ec98938_5534_1_201 ec98938_5534_1_262

@[reducible] noncomputable def ec98938_5534_1_294 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_291

@[reducible] noncomputable def ec98938_5534_1_295 :
    Nat :=
  Nat.add ec98938_5534_1_260 ec98938_5534_1_213

@[reducible] noncomputable def ec98938_5534_1_296 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_293

@[reducible] noncomputable def ec98938_5534_1_297 :
    Nat :=
  Nat.add ec98938_5534_1_257 ec98938_5534_1_219

@[reducible] noncomputable def ec98938_5534_1_298 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_295

@[reducible] noncomputable def ec98938_5534_1_299 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_82) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_82 R (ec98938_5534_1_285 s R)

@[reducible] noncomputable def ec98938_5534_1_300 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_297

@[reducible] noncomputable def ec98938_5534_1_301 :
    Nat :=
  Nat.add ec98938_5534_1_245 ec98938_5534_1_246

@[reducible] noncomputable def ec98938_5534_1_302 :
    Nat :=
  Nat.add ec98938_5534_1_237 ec98938_5534_1_258

@[reducible] noncomputable def ec98938_5534_1_303 :
    Nat :=
  Nat.add ec98938_5534_1_250 ec98938_5534_1_254

@[reducible] noncomputable def ec98938_5534_1_304 :
    Nat :=
  Nat.add ec98938_5534_1_247 ec98938_5534_1_259

@[reducible] noncomputable def ec98938_5534_1_305 :
    Nat :=
  Nat.add ec98938_5534_1_244 ec98938_5534_1_261

@[reducible] noncomputable def ec98938_5534_1_306 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_304

@[reducible] noncomputable def ec98938_5534_1_309 :
    Nat :=
  Nat.add ec98938_5534_1_229 ec98938_5534_1_286

@[reducible] noncomputable def ec98938_5534_1_310 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_309

@[reducible] noncomputable def ec98938_5534_1_311 :
    Nat :=
  Nat.add ec98938_5534_1_252 ec98938_5534_1_275

@[reducible] noncomputable def ec98938_5534_1_313 :
    Nat :=
  Nat.add ec98938_5534_1_292 ec98938_5534_1_222

@[reducible] noncomputable def ec98938_5534_1_314 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec98938_5534_1_311

@[reducible] noncomputable def ec98938_5534_1_315 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_313

@[reducible] noncomputable def ec98938_5534_1_316 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_93) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R)

@[reducible] noncomputable def ec98938_5534_1_318 :
    Nat :=
  Nat.add ec98938_5534_1_235 ec98938_5534_1_301

@[reducible] noncomputable def ec98938_5534_1_319 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_318

@[reducible] noncomputable def ec98938_5534_1_320 :
    Nat :=
  Nat.add ec98938_5534_1_242 ec98938_5534_1_302

@[reducible] noncomputable def ec98938_5534_1_321 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_320

@[reducible] noncomputable def ec98938_5534_1_322 :
    Nat :=
  Nat.add ec98938_5534_1_271 ec98938_5534_1_278

@[reducible] noncomputable def ec98938_5534_1_323 :
    Nat :=
  Nat.add ec98938_5534_1_264 ec98938_5534_1_287

@[reducible] noncomputable def ec98938_5534_1_324 :
    Nat :=
  Nat.add ec98938_5534_1_303 ec98938_5534_1_248

@[reducible] noncomputable def ec98938_5534_1_325 :
    Nat :=
  Nat.add ec98938_5534_1_305 ec98938_5534_1_251

@[reducible] noncomputable def ec98938_5534_1_326 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_324

@[reducible] noncomputable def ec98938_5534_1_327 :
    Nat :=
  ec98938_5534_1_8 ec98938_5534_1_325

@[reducible] noncomputable def ec98938_5534_1_328 :
    Nat :=
  Nat.add ec98938_5534_1_314 ec98938_5534_1_199

@[reducible] noncomputable def ec98938_5534_1_329 :
    Nat :=
  Nat.add ec98938_5534_1_288 ec98938_5534_1_280

@[reducible] noncomputable def ec98938_5534_1_330 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_96) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J)

@[reducible] noncomputable def ec98938_5534_1_331 :
    Nat :=
  Nat.add ec98938_5534_1_281 ec98938_5534_1_298

@[reducible] noncomputable def ec98938_5534_1_333 :
    Nat :=
  Nat.add ec98938_5534_1_205 ec98938_5534_1_322

@[reducible] noncomputable def ec98938_5534_1_334 :
    Nat :=
  Nat.add ec98938_5534_1_300 ec98938_5534_1_296

@[reducible] noncomputable def ec98938_5534_1_335 :
    Nat :=
  Nat.add ec98938_5534_1_294 ec98938_5534_1_321

@[reducible] noncomputable def ec98938_5534_1_336 :
    Nat :=
  Nat.add ec98938_5534_1_273 ec98938_5534_1_329

@[reducible] noncomputable def ec98938_5534_1_337 :
    Nat :=
  Nat.add ec98938_5534_1_270 ec98938_5534_1_331

@[reducible] noncomputable def ec98938_5534_1_338 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_102) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J)

@[reducible] noncomputable def ec98938_5534_1_339 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_104) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J)

@[reducible] noncomputable def ec98938_5534_1_340 :
    Nat :=
  Nat.add ec98938_5534_1_306 ec98938_5534_1_334

@[reducible] noncomputable def ec98938_5534_1_341 :
    Nat :=
  Nat.add ec98938_5534_1_319 ec98938_5534_1_323

@[reducible] noncomputable def ec98938_5534_1_342 :
    Nat :=
  Nat.add ec98938_5534_1_326 ec98938_5534_1_327

@[reducible] noncomputable def ec98938_5534_1_343 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_106) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J)

@[reducible] noncomputable def ec98938_5534_1_344 :
    Nat :=
  Nat.add ec98938_5534_1_328 ec98938_5534_1_333

@[reducible] noncomputable def ec98938_5534_1_345 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_111) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_111 J (ec98938_5534_1_343 s R J)

@[reducible] noncomputable def ec98938_5534_1_347 :
    Nat :=
  Nat.add ec98938_5534_1_315 ec98938_5534_1_335

@[reducible] noncomputable def ec98938_5534_1_348 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_115) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J)

@[reducible] noncomputable def ec98938_5534_1_349 :
    Nat :=
  Nat.add ec98938_5534_1_310 ec98938_5534_1_342

@[reducible] noncomputable def ec98938_5534_1_350 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_120) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J)

@[reducible] noncomputable def ec98938_5534_1_352 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_125) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_125 (ec98938_5534_1_25 s) (ec98938_5534_1_350 s R J)

@[reducible] noncomputable def ec98938_5534_1_353 :
    Nat :=
  Nat.add ec98938_5534_1_337 ec98938_5534_1_336

@[reducible] noncomputable def ec98938_5534_1_354 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_128) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J)

@[reducible] noncomputable def ec98938_5534_1_355 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_138) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J)

@[reducible] noncomputable def ec98938_5534_1_356 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_141) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_141 (ec98938_5534_1_126 s) (ec98938_5534_1_355 s R J)

@[reducible] noncomputable def ec98938_5534_1_357 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_146) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J)

@[reducible] noncomputable def ec98938_5534_1_358 :
    Nat :=
  Nat.add ec98938_5534_1_347 ec98938_5534_1_340

@[reducible] noncomputable def ec98938_5534_1_359 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_150) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J)

@[reducible] noncomputable def ec98938_5534_1_360 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_154) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J)

@[reducible] noncomputable def ec98938_5534_1_361 :
    Nat :=
  Nat.add ec98938_5534_1_349 ec98938_5534_1_341

@[reducible] noncomputable def ec98938_5534_1_362 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) ec98938_5534_1_163) :=
  fun (s : Nat) (R J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J)

@[reducible] noncomputable def ec98938_5534_1_366 :
    Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

@[reducible] noncomputable def ec98938_5534_1_379 :
    Nat :=
  Nat.add ec98938_5534_1_344 ec98938_5534_1_358

@[reducible] noncomputable def ec98938_5534_1_380 :
    Nat :=
  Nat.add ec98938_5534_1_353 ec98938_5534_1_361

@[reducible] noncomputable def ec98938_7219_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_0

@[reducible] noncomputable def ec98938_7219_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_7219_1_1

@[reducible] noncomputable def ec98938_7219_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7219_1_3

@[reducible] noncomputable def ec98938_7219_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_5

@[reducible] noncomputable def ec98938_7219_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7219_1_2

@[reducible] noncomputable def ec98938_7219_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_3

@[reducible] noncomputable def ec98938_7219_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7219_1_10

@[reducible] noncomputable def ec98938_7219_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_4

@[reducible] noncomputable def ec98938_7219_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec98938_7219_1_6

@[reducible] noncomputable def ec98938_7219_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_26

@[reducible] noncomputable def ec98938_7219_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_26

@[reducible] noncomputable def ec98938_7219_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7219_1_28

@[reducible] noncomputable def ec98938_7219_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_18

@[reducible] noncomputable def ec98938_7219_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7219_1_27

@[reducible] noncomputable def ec98938_7219_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_25

@[reducible] noncomputable def ec98938_7219_1_45 :
    Nat :=
  ec98938_7219_1_38 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_46 :
    Nat :=
  ec98938_7219_1_34 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_27

@[reducible] noncomputable def ec98938_7219_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_30

@[reducible] noncomputable def ec98938_7219_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec98938_7219_1_31

@[reducible] noncomputable def ec98938_7219_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_7219_1_20

@[reducible] noncomputable def ec98938_7219_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_52

@[reducible] noncomputable def ec98938_7219_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_54

@[reducible] noncomputable def ec98938_7219_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_54

@[reducible] noncomputable def ec98938_7219_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_39

@[reducible] noncomputable def ec98938_7219_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_39

@[reducible] noncomputable def ec98938_7219_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_52

@[reducible] noncomputable def ec98938_7219_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_40

@[reducible] noncomputable def ec98938_7219_1_72 :
    Nat :=
  ec98938_7219_1_55 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_47

@[reducible] noncomputable def ec98938_7219_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7219_1_46

@[reducible] noncomputable def ec98938_7219_1_75 :
    Nat :=
  ec98938_7219_1_34 ec98938_7219_1_2

@[reducible] noncomputable def ec98938_7219_1_76 :
    Nat :=
  ec98938_7219_1_66 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_77 :
    Nat :=
  ec98938_7219_1_61 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_78 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7219_1_45

@[reducible] noncomputable def ec98938_7219_1_79 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7219_1_47

@[reducible] noncomputable def ec98938_7219_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_48

@[reducible] noncomputable def ec98938_7219_1_81 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) (nat_lit 1) (ec98938_7219_1_17 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132))

@[reducible] noncomputable def ec98938_7219_1_82 :
    Nat :=
  ec98938_7219_1_60 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_83 :
    Nat :=
  ec98938_7219_1_70 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_43

@[reducible] noncomputable def ec98938_7219_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_73

@[reducible] noncomputable def ec98938_7219_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_84

@[reducible] noncomputable def ec98938_7219_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_84

@[reducible] noncomputable def ec98938_7219_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_71

@[reducible] noncomputable def ec98938_7219_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_71

@[reducible] noncomputable def ec98938_7219_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_73

@[reducible] noncomputable def ec98938_7219_1_96 :
    Nat :=
  ec98938_7219_1_89 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec98938_7219_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec98938_7219_1_99 :
    Nat :=
  ec98938_7219_1_61 ec98938_7219_1_1

@[reducible] noncomputable def ec98938_7219_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec98938_7219_1_101 :
    Nat :=
  ec98938_7219_1_85 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) ec98938_7219_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7219_1_73

@[reducible] noncomputable def ec98938_7219_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec98938_7219_1_107 :
    Nat :=
  ec98938_7219_1_90 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5504))

@[reducible] noncomputable def ec98938_7219_1_109 :
    Nat :=
  ec98938_7219_1_92 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_110 :
    Nat :=
  ec98938_7219_1_66 ec98938_7219_1_10

@[reducible] noncomputable def ec98938_7219_1_111 :
    Nat :=
  ec98938_7219_1_91 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_112 :
    Nat :=
  ec98938_7219_1_64 ec98938_7219_1_10

@[reducible] noncomputable def ec98938_7219_1_113 :
    Nat :=
  ec98938_7219_1_87 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def ec98938_7219_1_115 :
    Nat :=
  ec98938_7219_1_60 ec98938_7219_1_1

@[reducible] noncomputable def ec98938_7219_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_71

@[reducible] noncomputable def ec98938_7219_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) ec98938_7219_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260))

@[reducible] noncomputable def ec98938_7219_1_118 :
    Nat :=
  ec98938_7219_1_70 ec98938_7219_1_6

@[reducible] noncomputable def ec98938_7219_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_80

@[reducible] noncomputable def ec98938_7219_1_120 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_74

@[reducible] noncomputable def ec98938_7219_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_116

@[reducible] noncomputable def ec98938_7219_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_116

@[reducible] noncomputable def ec98938_7219_1_125 :
    Nat → Nat :=
  Nat.add ec98938_7219_1_107

@[reducible] noncomputable def ec98938_7219_1_126 :
    Nat :=
  ec98938_7219_1_64 ec98938_7219_1_28

@[reducible] noncomputable def ec98938_7219_1_128 :
    Nat :=
  ec98938_7219_1_122 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_119

@[reducible] noncomputable def ec98938_7219_1_130 :
    Nat :=
  ec98938_7219_1_92 ec98938_7219_1_3

@[reducible] noncomputable def ec98938_7219_1_131 :
    Nat :=
  ec98938_7219_1_91 ec98938_7219_1_0

@[reducible] noncomputable def ec98938_7219_1_132 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7219_1_113

@[reducible] noncomputable def ec98938_7219_1_133 :
    Nat :=
  ec98938_7219_1_89 ec98938_7219_1_5

@[reducible] noncomputable def ec98938_7219_1_134 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7219_1_109

@[reducible] noncomputable def ec98938_7219_1_135 :
    Nat :=
  ec98938_7219_1_87 ec98938_7219_1_5

@[reducible] noncomputable def ec98938_7219_1_136 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7219_1_101

@[reducible] noncomputable def ec98938_7219_1_137 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7219_1_112

@[reducible] noncomputable def ec98938_7219_1_138 :
    Nat :=
  ec98938_7219_1_70 ec98938_7219_1_31

@[reducible] noncomputable def ec98938_7219_1_139 :
    Nat :=
  ec98938_7219_1_85 ec98938_7219_1_3

@[reducible] noncomputable def ec98938_7219_1_140 :
    Nat :=
  ec98938_7219_1_123 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_141 :
    Nat :=
  ec98938_7219_1_60 ec98938_7219_1_20

@[reducible] noncomputable def ec98938_7219_1_142 :
    Nat :=
  ec98938_7219_1_55 ec98938_7219_1_31

@[reducible] noncomputable def ec98938_7219_1_144 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7219_1_99

@[reducible] noncomputable def ec98938_7219_1_147 :
    Nat :=
  ec98938_7219_1_123 ec98938_7219_1_0

@[reducible] noncomputable def ec98938_7219_1_148 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7219_1_142

@[reducible] noncomputable def ec98938_7219_1_149 :
    Nat :=
  ec98938_7219_1_92 ec98938_7219_1_27

@[reducible] noncomputable def ec98938_7219_1_150 :
    Nat :=
  ec98938_7219_1_89 ec98938_7219_1_25

@[reducible] noncomputable def ec98938_7219_1_151 :
    Nat :=
  ec98938_7219_1_91 ec98938_7219_1_18

@[reducible] noncomputable def ec98938_7219_1_152 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7219_1_130

@[reducible] noncomputable def ec98938_7219_1_154 :
    Nat :=
  ec98938_7219_1_90 ec98938_7219_1_18

@[reducible] noncomputable def ec98938_7219_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_129

@[reducible] noncomputable def ec98938_7219_1_156 :
    Nat :=
  ec98938_7219_1_87 ec98938_7219_1_25

@[reducible] noncomputable def ec98938_7219_1_157 :
    Nat :=
  ec98938_7219_1_85 ec98938_7219_1_27

@[reducible] noncomputable def ec98938_7219_1_158 :
    Nat :=
  Nat.add ec98938_7219_1_135 (nat_lit 0)

@[reducible] noncomputable def ec98938_7219_1_161 :
    Nat :=
  ec98938_7219_1_85 ec98938_7219_1_47

@[reducible] noncomputable def ec98938_7219_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_155

@[reducible] noncomputable def ec98938_7219_1_163 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7219_1_150

@[reducible] noncomputable def ec98938_7219_1_164 :
    Nat :=
  ec98938_7219_1_123 ec98938_7219_1_18

@[reducible] noncomputable def ec98938_7219_1_166 :
    Nat :=
  ec98938_7219_1_91 ec98938_7219_1_40

@[reducible] noncomputable def ec98938_7219_1_167 :
    Nat :=
  ec98938_7219_1_89 ec98938_7219_1_43

@[reducible] noncomputable def ec98938_7219_1_168 :
    Nat :=
  ec98938_7219_1_90 ec98938_7219_1_40

@[reducible] noncomputable def ec98938_7219_1_169 :
    Nat :=
  ec98938_7219_1_92 ec98938_7219_1_47

@[reducible] noncomputable def ec98938_7219_1_170 :
    Nat :=
  ec98938_7219_1_122 ec98938_7219_1_18

@[reducible] noncomputable def ec98938_7219_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_162

@[reducible] noncomputable def ec98938_7219_1_173 :
    Nat :=
  ec98938_7219_1_122 ec98938_7219_1_40

@[reducible] noncomputable def ec98938_7219_1_174 :
    Nat :=
  ec98938_7219_1_123 ec98938_7219_1_40

@[reducible] noncomputable def ec98938_7219_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7219_1_169

@[reducible] noncomputable def ec98938_7219_1_176 :
    Nat :=
  Nat.add ec98938_7219_1_78 ec98938_7219_1_75

@[reducible] noncomputable def ec98938_7219_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec98938_7219_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec98938_7219_1_6 ec98938_7219_1_16 ec98938_7219_1_100

@[reducible] noncomputable def ec98938_7219_1_178 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_7219_1_1) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec98938_7219_1_1 (ec98938_7219_1_17 s) ec98938_7219_1_117

@[reducible] noncomputable def ec98938_7219_1_179 :
    Nat :=
  Nat.add ec98938_7219_1_77 ec98938_7219_1_115

@[reducible] noncomputable def ec98938_7219_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_171

@[reducible] noncomputable def ec98938_7219_1_183 :
    Nat :=
  Nat.add ec98938_7219_1_110 ec98938_7219_1_76

@[reducible] noncomputable def ec98938_7219_1_184 :
    Nat :=
  ec98938_7219_1_123 ec98938_7219_1_71

@[reducible] noncomputable def ec98938_7219_1_185 :
    Nat :=
  ec98938_7219_1_122 ec98938_7219_1_71

@[reducible] noncomputable def ec98938_7219_1_186 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_3) :=
  fun (s : Nat) ↦ ec98938_7219_1_21 (ec98938_7219_1_32 s) ec98938_7219_1_97

@[reducible] noncomputable def ec98938_7219_1_188 :
    Nat :=
  Nat.add ec98938_7219_1_72 ec98938_7219_1_138

@[reducible] noncomputable def ec98938_7219_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_180

@[reducible] noncomputable def ec98938_7219_1_190 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_179

@[reducible] noncomputable def ec98938_7219_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7219_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_7219_1_10 ec98938_7219_1_58 ec98938_7219_1_98

@[reducible] noncomputable def ec98938_7219_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec98938_7219_1_5 ec98938_7219_1_69 ec98938_7219_1_114

@[reducible] noncomputable def ec98938_7219_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_189

@[reducible] noncomputable def ec98938_7219_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7219_1_196

@[reducible] noncomputable def ec98938_7219_1_198 :
    Nat :=
  ec98938_7219_1_7 ec98938_7219_1_188

@[reducible] noncomputable def ec98938_7219_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7219_1_196

@[reducible] noncomputable def ec98938_7219_1_200 :
    Nat :=
  Nat.add ec98938_7219_1_148 ec98938_7219_1_118

@[reducible] noncomputable def ec98938_7219_1_201 :
    Nat :=
  ec98938_7219_1_199 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_202 :
    Nat :=
  Nat.add ec98938_7219_1_156 ec98938_7219_1_96

@[reducible] noncomputable def ec98938_7219_1_203 :
    Nat :=
  ec98938_7219_1_125 ec98938_7219_1_151

@[reducible] noncomputable def ec98938_7219_1_204 :
    Nat :=
  Nat.add ec98938_7219_1_144 ec98938_7219_1_141

@[reducible] noncomputable def ec98938_7219_1_205 :
    Nat :=
  ec98938_7219_1_197 (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_208 :
    Nat :=
  Nat.add ec98938_7219_1_139 ec98938_7219_1_157

@[reducible] noncomputable def ec98938_7219_1_209 :
    Nat :=
  ec98938_7219_1_125 ec98938_7219_1_166

@[reducible] noncomputable def ec98938_7219_1_210 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_4

@[reducible] noncomputable def ec98938_7219_1_211 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7219_1_201

@[reducible] noncomputable def ec98938_7219_1_212 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_4

@[reducible] noncomputable def ec98938_7219_1_214 :
    Nat :=
  Nat.add ec98938_7219_1_136 ec98938_7219_1_149

@[reducible] noncomputable def ec98938_7219_1_215 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7219_1_205

@[reducible] noncomputable def ec98938_7219_1_217 :
    Nat :=
  ec98938_7219_1_7 ec98938_7219_1_202

@[reducible] noncomputable def ec98938_7219_1_218 :
    Nat → Nat :=
  Nat.add ec98938_7219_1_214

@[reducible] noncomputable def ec98938_7219_1_219 :
    Nat :=
  Nat.add ec98938_7219_1_164 ec98938_7219_1_128

@[reducible] noncomputable def ec98938_7219_1_220 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_30

@[reducible] noncomputable def ec98938_7219_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec98938_7219_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec98938_7219_1_31 ec98938_7219_1_14 ec98938_7219_1_177

@[reducible] noncomputable def ec98938_7219_1_223 :
    Nat :=
  Nat.add ec98938_7219_1_132 ec98938_7219_1_167

@[reducible] noncomputable def ec98938_7219_1_224 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_30

@[reducible] noncomputable def ec98938_7219_1_226 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_0) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98938_7219_1_0 (ec98938_7219_1_159 M) ec98938_7219_1_106

@[reducible] noncomputable def ec98938_7219_1_229 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_4) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_4 (ec98938_7219_1_159 M) ec98938_7219_1_108

@[reducible] noncomputable def ec98938_7219_1_230 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 863)) ec98938_7219_1_211

@[reducible] noncomputable def ec98938_7219_1_231 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_48

@[reducible] noncomputable def ec98938_7219_1_232 :
    Nat :=
  Nat.add ec98938_7219_1_157 ec98938_7219_1_161

@[reducible] noncomputable def ec98938_7219_1_233 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_27) :=
  fun (s : Nat) ↦ ec98938_7219_1_42 ec98938_7219_1_16 (ec98938_7219_1_186 s)

@[reducible] noncomputable def ec98938_7219_1_235 :
    Nat :=
  Nat.add ec98938_7219_1_168 ec98938_7219_1_154

@[reducible] noncomputable def ec98938_7219_1_236 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_48

@[reducible] noncomputable def ec98938_7219_1_238 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_80

@[reducible] noncomputable def ec98938_7219_1_239 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7219_1_28) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_7219_1_28 (ec98938_7219_1_17 s) ec98938_7219_1_191

@[reducible] noncomputable def ec98938_7219_1_240 :
    Nat :=
  Nat.add ec98938_7219_1_183 ec98938_7219_1_126

@[reducible] noncomputable def ec98938_7219_1_241 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_80

@[reducible] noncomputable def ec98938_7219_1_242 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_119

@[reducible] noncomputable def ec98938_7219_1_243 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_119

@[reducible] noncomputable def ec98938_7219_1_245 :
    Nat :=
  Nat.add ec98938_7219_1_173 ec98938_7219_1_170

@[reducible] noncomputable def ec98938_7219_1_246 :
    Nat :=
  Nat.mul (nat_lit 2) ec98938_7219_1_241

@[reducible] noncomputable def ec98938_7219_1_248 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_129

@[reducible] noncomputable def ec98938_7219_1_249 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_129

@[reducible] noncomputable def ec98938_7219_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec98938_7219_1_52 ec98938_7219_1_222

@[reducible] noncomputable def ec98938_7219_1_257 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_155

@[reducible] noncomputable def ec98938_7219_1_258 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_155

@[reducible] noncomputable def ec98938_7219_1_259 :
    Nat :=
  Nat.add ec98938_7219_1_174 ec98938_7219_1_185

@[reducible] noncomputable def ec98938_7219_1_260 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7219_1_257

@[reducible] noncomputable def ec98938_7219_1_261 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_162

@[reducible] noncomputable def ec98938_7219_1_262 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_162

@[reducible] noncomputable def ec98938_7219_1_265 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7219_1_2) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec98938_7219_1_2 (ec98938_7219_1_216 s) (ec98938_7219_1_81 s)

@[reducible] noncomputable def ec98938_7219_1_270 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7219_1_39 (ec98938_7219_1_239 s)

@[reducible] noncomputable def ec98938_7219_1_271 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7219_1_261

@[reducible] noncomputable def ec98938_7219_1_273 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_171

@[reducible] noncomputable def ec98938_7219_1_274 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_171

@[reducible] noncomputable def ec98938_7219_1_275 :
    Nat :=
  Nat.add ec98938_7219_1_232 ec98938_7219_1_130

@[reducible] noncomputable def ec98938_7219_1_276 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_18) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98938_7219_1_18 ec98938_7219_1_65 (ec98938_7219_1_226 M)

@[reducible] noncomputable def ec98938_7219_1_277 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_180

@[reducible] noncomputable def ec98938_7219_1_278 :
    Nat :=
  Nat.add ec98938_7219_1_208 ec98938_7219_1_169

@[reducible] noncomputable def ec98938_7219_1_279 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_180

@[reducible] noncomputable def ec98938_7219_1_280 :
    Nat :=
  Nat.add ec98938_7219_1_235 ec98938_7219_1_131

@[reducible] noncomputable def ec98938_7219_1_281 :
    Nat :=
  ec98938_7219_1_197 ec98938_7219_1_189

@[reducible] noncomputable def ec98938_7219_1_282 :
    Nat :=
  ec98938_7219_1_199 ec98938_7219_1_189

@[reducible] noncomputable def ec98938_7219_1_285 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7219_1_26 (ec98938_7219_1_265 s)

@[reducible] noncomputable def ec98938_7219_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec98938_7219_1_25 ec98938_7219_1_182 ec98938_7219_1_193

@[reducible] noncomputable def ec98938_7219_1_289 :
    Nat :=
  Nat.add ec98938_7219_1_147 ec98938_7219_1_245

@[reducible] noncomputable def ec98938_7219_1_292 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_3) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_21 (ec98938_7219_1_254 s R) ec98938_7219_1_97

@[reducible] noncomputable def ec98938_7219_1_293 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec98938_7219_1_20) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec98938_7219_1_20 (ec98938_7219_1_216 s) (ec98938_7219_1_178 s)

@[reducible] noncomputable def ec98938_7219_1_295 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_40) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98938_7219_1_40 (ec98938_7219_1_15 M) (ec98938_7219_1_276 M)

@[reducible] noncomputable def ec98938_7219_1_296 :
    Nat :=
  Nat.add ec98938_7219_1_210 ec98938_7219_1_224

@[reducible] noncomputable def ec98938_7219_1_297 :
    Nat :=
  Nat.add ec98938_7219_1_217 ec98938_7219_1_223

@[reducible] noncomputable def ec98938_7219_1_298 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_30) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_30 (ec98938_7219_1_192 s M) (ec98938_7219_1_229 M)

@[reducible] noncomputable def ec98938_7219_1_299 :
    Nat :=
  Nat.add ec98938_7219_1_220 ec98938_7219_1_231

@[reducible] noncomputable def ec98938_7219_1_300 :
    Nat :=
  Nat.add ec98938_7219_1_243 ec98938_7219_1_201

@[reducible] noncomputable def ec98938_7219_1_302 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec98938_7219_1_54 (ec98938_7219_1_293 s)

@[reducible] noncomputable def ec98938_7219_1_307 :
    Nat :=
  Nat.add ec98938_7219_1_175 ec98938_7219_1_275

@[reducible] noncomputable def ec98938_7219_1_308 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_300

@[reducible] noncomputable def ec98938_7219_1_309 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_299

@[reducible] noncomputable def ec98938_7219_1_311 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_71 (ec98938_7219_1_295 M)

@[reducible] noncomputable def ec98938_7219_1_313 :
    Nat :=
  Nat.add ec98938_7219_1_246 ec98938_7219_1_231

@[reducible] noncomputable def ec98938_7219_1_317 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec98938_7219_1_71) :=
  fun (M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec98938_7219_1_71 R (ec98938_7219_1_295 M)

@[reducible] noncomputable def ec98938_7219_1_318 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_47) :=
  fun (s : Nat) ↦ ec98938_7219_1_79 (ec98938_7219_1_228 s) (ec98938_7219_1_233 s)

@[reducible] noncomputable def ec98938_7219_1_319 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_313

@[reducible] noncomputable def ec98938_7219_1_320 :
    Nat :=
  Nat.add ec98938_7219_1_203 ec98938_7219_1_280

@[reducible] noncomputable def ec98938_7219_1_321 :
    Nat :=
  Nat.add ec98938_7219_1_215 ec98938_7219_1_273

@[reducible] noncomputable def ec98938_7219_1_322 :
    Nat :=
  ec98938_7219_1_218 ec98938_7219_1_278

@[reducible] noncomputable def ec98938_7219_1_323 :
    Nat :=
  Nat.add ec98938_7219_1_201 ec98938_7219_1_282

@[reducible] noncomputable def ec98938_7219_1_324 :
    Nat :=
  Nat.add ec98938_7219_1_249 ec98938_7219_1_242

@[reducible] noncomputable def ec98938_7219_1_325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 28)) ec98938_7219_1_321

@[reducible] noncomputable def ec98938_7219_1_328 :
    Nat :=
  Nat.add ec98938_7219_1_238 ec98938_7219_1_262

@[reducible] noncomputable def ec98938_7219_1_329 :
    Nat :=
  Nat.add ec98938_7219_1_248 ec98938_7219_1_258

@[reducible] noncomputable def ec98938_7219_1_330 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_329

@[reducible] noncomputable def ec98938_7219_1_331 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec98938_7219_1_116 (ec98938_7219_1_317 M R)

@[reducible] noncomputable def ec98938_7219_1_336 :
    Nat :=
  Nat.add ec98938_7219_1_219 ec98938_7219_1_289

@[reducible] noncomputable def ec98938_7219_1_340 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ ec98938_7219_1_103 (ec98938_7219_1_318 s)

@[reducible] noncomputable def ec98938_7219_1_347 :
    Nat :=
  Nat.add ec98938_7219_1_260 ec98938_7219_1_273

@[reducible] noncomputable def ec98938_7219_1_348 :
    Nat :=
  Nat.add ec98938_7219_1_271 ec98938_7219_1_273

@[reducible] noncomputable def ec98938_7219_1_349 :
    Nat :=
  Nat.add ec98938_7219_1_274 ec98938_7219_1_279

@[reducible] noncomputable def ec98938_7219_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec98938_7219_1_348

@[reducible] noncomputable def ec98938_7219_1_351 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_27) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_42 (ec98938_7219_1_228 s) (ec98938_7219_1_292 s R)

@[reducible] noncomputable def ec98938_7219_1_352 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_349

@[reducible] noncomputable def ec98938_7219_1_353 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_48) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_48 (ec98938_7219_1_206 s M) (ec98938_7219_1_298 s M)

@[reducible] noncomputable def ec98938_7219_1_354 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec98938_7219_1_43) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec98938_7219_1_43 (ec98938_7219_1_254 s R) ec98938_7219_1_288

@[reducible] noncomputable def ec98938_7219_1_355 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7219_1_47) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_79 (ec98938_7219_1_11 R) (ec98938_7219_1_351 s R)

@[reducible] noncomputable def ec98938_7219_1_356 :
    Nat :=
  Nat.add ec98938_7219_1_212 ec98938_7219_1_324

@[reducible] noncomputable def ec98938_7219_1_358 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_356

@[reducible] noncomputable def ec98938_7219_1_359 :
    Nat :=
  Nat.add ec98938_7219_1_281 ec98938_7219_1_296

@[reducible] noncomputable def ec98938_7219_1_362 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec98938_7219_1_84 (ec98938_7219_1_354 s R)

@[reducible] noncomputable def ec98938_7219_1_367 :
    Nat :=
  Nat.add ec98938_7219_1_236 ec98938_7219_1_328

@[reducible] noncomputable def ec98938_7219_1_368 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_359

@[reducible] noncomputable def ec98938_7219_1_369 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_80) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_80 (ec98938_7219_1_17 s) (ec98938_7219_1_353 s M)

@[reducible] noncomputable def ec98938_7219_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec98938_7219_1_367

@[reducible] noncomputable def ec98938_7219_1_371 :
    Nat :=
  Nat.add ec98938_7219_1_230 ec98938_7219_1_330

@[reducible] noncomputable def ec98938_7219_1_376 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_103 (ec98938_7219_1_355 s R)

@[reducible] noncomputable def ec98938_7219_1_380 :
    Nat :=
  Nat.add ec98938_7219_1_277 ec98938_7219_1_323

@[reducible] noncomputable def ec98938_7219_1_382 :
    Nat :=
  ec98938_7219_1_13 ec98938_7219_1_380

@[reducible] noncomputable def ec98938_7219_1_383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_119) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_119 ec98938_7219_1_65 (ec98938_7219_1_369 s M)

@[reducible] noncomputable def ec98938_7219_1_385 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_129) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_129 (ec98938_7219_1_15 M) (ec98938_7219_1_383 s M)

@[reducible] noncomputable def ec98938_7219_1_386 :
    Nat :=
  Nat.add ec98938_7219_1_319 ec98938_7219_1_347

@[reducible] noncomputable def ec98938_7219_1_388 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_155) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_155 R (ec98938_7219_1_385 s M)

@[reducible] noncomputable def ec98938_7219_1_389 :
    Nat :=
  Nat.add ec98938_7219_1_350 ec98938_7219_1_325

@[reducible] noncomputable def ec98938_7219_1_390 :
    Nat :=
  Nat.add ec98938_7219_1_358 ec98938_7219_1_309

@[reducible] noncomputable def ec98938_7219_1_393 :
    Nat :=
  Nat.add ec98938_7219_1_308 ec98938_7219_1_382

@[reducible] noncomputable def ec98938_7219_1_395 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_162) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_162 (ec98938_7219_1_121 s R) (ec98938_7219_1_388 s M R)

@[reducible] noncomputable def ec98938_7219_1_396 :
    Nat :=
  Nat.add ec98938_7219_1_370 ec98938_7219_1_371

@[reducible] noncomputable def ec98938_7219_1_399 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_171) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_171 (ec98938_7219_1_247 s R) (ec98938_7219_1_395 s M R)

@[reducible] noncomputable def ec98938_7219_1_401 :
    Nat :=
  Nat.add ec98938_7219_1_368 ec98938_7219_1_390

@[reducible] noncomputable def ec98938_7219_1_402 :
    Nat :=
  Nat.add ec98938_7219_1_352 ec98938_7219_1_393

@[reducible] noncomputable def ec98938_7219_1_405 :
    Nat :=
  Nat.add ec98938_7219_1_389 ec98938_7219_1_386

@[reducible] noncomputable def ec98938_7219_1_407 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_180) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_180 (ec98938_7219_1_294 s M) (ec98938_7219_1_399 s M R)

@[reducible] noncomputable def ec98938_7219_1_410 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5504) ec98938_7219_1_189) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5504) ec98938_7219_1_189 (ec98938_7219_1_264 s M) (ec98938_7219_1_407 s M R)

@[reducible] noncomputable def ec98938_7219_1_415 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5504) ec98938_7219_1_196 (ec98938_7219_1_410 s M R)

@[reducible] noncomputable def ec98938_7219_1_428 :
    Nat :=
  Nat.add ec98938_7219_1_396 ec98938_7219_1_402

@[reducible] noncomputable def ec98938_7219_1_432 :
    Nat :=
  Nat.add ec98938_7219_1_401 ec98938_7219_1_405

@[reducible] noncomputable def ec98938_7285_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_6 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_1

@[reducible] noncomputable def ec98938_7285_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_3

@[reducible] noncomputable def ec98938_7285_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_9

@[reducible] noncomputable def ec98938_7285_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7285_1_2

@[reducible] noncomputable def ec98938_7285_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_7285_1_8

@[reducible] noncomputable def ec98938_7285_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_7285_1_1

@[reducible] noncomputable def ec98938_7285_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) ec98938_7285_1_11

@[reducible] noncomputable def ec98938_7285_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_23

@[reducible] noncomputable def ec98938_7285_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_23

@[reducible] noncomputable def ec98938_7285_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_28

@[reducible] noncomputable def ec98938_7285_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_28

@[reducible] noncomputable def ec98938_7285_1_39 :
    Nat :=
  ec98938_7285_1_33 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_40 :
    Nat :=
  ec98938_7285_1_32 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_41 :
    Nat :=
  ec98938_7285_1_30 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_22

@[reducible] noncomputable def ec98938_7285_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec98938_7285_1_18

@[reducible] noncomputable def ec98938_7285_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_7285_1_24

@[reducible] noncomputable def ec98938_7285_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_20

@[reducible] noncomputable def ec98938_7285_1_46 :
    Nat :=
  ec98938_7285_1_34 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_22

@[reducible] noncomputable def ec98938_7285_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_18

@[reducible] noncomputable def ec98938_7285_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_52

@[reducible] noncomputable def ec98938_7285_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_52

@[reducible] noncomputable def ec98938_7285_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_44

@[reducible] noncomputable def ec98938_7285_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_44

@[reducible] noncomputable def ec98938_7285_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec98938_7285_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec98938_7285_1_52

@[reducible] noncomputable def ec98938_7285_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_45

@[reducible] noncomputable def ec98938_7285_1_70 :
    Nat :=
  ec98938_7285_1_54 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_49

@[reducible] noncomputable def ec98938_7285_1_73 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7285_1_40

@[reducible] noncomputable def ec98938_7285_1_74 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) (nat_lit 1) (ec98938_7285_1_13 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132))

@[reducible] noncomputable def ec98938_7285_1_75 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_46

@[reducible] noncomputable def ec98938_7285_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_49

@[reducible] noncomputable def ec98938_7285_1_77 :
    Nat :=
  ec98938_7285_1_34 ec98938_7285_1_11

@[reducible] noncomputable def ec98938_7285_1_78 :
    Nat :=
  Nat.mul (nat_lit 1024) ec98938_7285_1_39

@[reducible] noncomputable def ec98938_7285_1_79 :
    Nat :=
  ec98938_7285_1_30 ec98938_7285_1_2

@[reducible] noncomputable def ec98938_7285_1_80 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_41

@[reducible] noncomputable def ec98938_7285_1_81 :
    Nat :=
  ec98938_7285_1_58 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_82 :
    Nat :=
  ec98938_7285_1_57 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_83 :
    Nat :=
  ec98938_7285_1_63 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_69

@[reducible] noncomputable def ec98938_7285_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_69

@[reducible] noncomputable def ec98938_7285_1_87 :
    Nat :=
  ec98938_7285_1_85 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_88 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_72

@[reducible] noncomputable def ec98938_7285_1_89 :
    Nat :=
  ec98938_7285_1_63 ec98938_7285_1_8

@[reducible] noncomputable def ec98938_7285_1_90 :
    Nat :=
  ec98938_7285_1_84 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_92 :
    Nat :=
  ec98938_7285_1_57 ec98938_7285_1_1

@[reducible] noncomputable def ec98938_7285_1_93 :
    Nat :=
  ec98938_7285_1_58 ec98938_7285_1_8

@[reducible] noncomputable def ec98938_7285_1_94 :
    Nat :=
  ec98938_7285_1_54 ec98938_7285_1_1

@[reducible] noncomputable def ec98938_7285_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_72

@[reducible] noncomputable def ec98938_7285_1_96 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_82

@[reducible] noncomputable def ec98938_7285_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) (nat_lit 1) ec98938_7285_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140))

@[reducible] noncomputable def ec98938_7285_1_98 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec98938_7285_1_80

@[reducible] noncomputable def ec98938_7285_1_99 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec98938_7285_1_75

@[reducible] noncomputable def ec98938_7285_1_100 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_94

@[reducible] noncomputable def ec98938_7285_1_101 :
    Nat :=
  ec98938_7285_1_57 ec98938_7285_1_18

@[reducible] noncomputable def ec98938_7285_1_102 :
    Nat :=
  ec98938_7285_1_54 ec98938_7285_1_18

@[reducible] noncomputable def ec98938_7285_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec98938_7285_1_6 ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec98938_7285_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec98938_7285_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec98938_7285_1_106 :
    Nat :=
  ec98938_7285_1_85 ec98938_7285_1_3

@[reducible] noncomputable def ec98938_7285_1_107 :
    Nat :=
  ec98938_7285_1_84 ec98938_7285_1_3

@[reducible] noncomputable def ec98938_7285_1_108 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_92

@[reducible] noncomputable def ec98938_7285_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_95

@[reducible] noncomputable def ec98938_7285_1_111 :
    Nat :=
  ec98938_7285_1_63 ec98938_7285_1_24

@[reducible] noncomputable def ec98938_7285_1_112 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_108

@[reducible] noncomputable def ec98938_7285_1_114 :
    Nat :=
  ec98938_7285_1_85 ec98938_7285_1_20

@[reducible] noncomputable def ec98938_7285_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_109

@[reducible] noncomputable def ec98938_7285_1_116 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_101

@[reducible] noncomputable def ec98938_7285_1_117 :
    Nat :=
  ec98938_7285_1_84 ec98938_7285_1_20

@[reducible] noncomputable def ec98938_7285_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_115

@[reducible] noncomputable def ec98938_7285_1_122 :
    Nat :=
  ec98938_7285_1_85 ec98938_7285_1_45

@[reducible] noncomputable def ec98938_7285_1_123 :
    Nat :=
  ec98938_7285_1_84 ec98938_7285_1_45

@[reducible] noncomputable def ec98938_7285_1_126 :
    Nat :=
  Nat.add ec98938_7285_1_78 ec98938_7285_1_77

@[reducible] noncomputable def ec98938_7285_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_120

@[reducible] noncomputable def ec98938_7285_1_129 :
    Nat :=
  Nat.add ec98938_7285_1_73 ec98938_7285_1_79

@[reducible] noncomputable def ec98938_7285_1_130 :
    Nat :=
  Nat.mul (nat_lit 2) ec98938_7285_1_123

@[reducible] noncomputable def ec98938_7285_1_132 :
    Nat :=
  Nat.add ec98938_7285_1_93 ec98938_7285_1_81

@[reducible] noncomputable def ec98938_7285_1_135 :
    Nat :=
  ec98938_7285_1_100 ec98938_7285_1_70

@[reducible] noncomputable def ec98938_7285_1_136 :
    Nat :=
  Nat.add ec98938_7285_1_83 ec98938_7285_1_93

@[reducible] noncomputable def ec98938_7285_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_128

@[reducible] noncomputable def ec98938_7285_1_139 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_7285_1_8) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec98938_7285_1_8 (ec98938_7285_1_16 M) ec98938_7285_1_104

@[reducible] noncomputable def ec98938_7285_1_140 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_1) :=
  fun (M : Nat) ↦ ec98938_7285_1_25 (ec98938_7285_1_16 M) ec98938_7285_1_103

@[reducible] noncomputable def ec98938_7285_1_141 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_9) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_9 (ec98938_7285_1_35 s) ec98938_7285_1_97

@[reducible] noncomputable def ec98938_7285_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_137

@[reducible] noncomputable def ec98938_7285_1_146 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_128) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_128 (ec98938_7285_1_7 R)

@[reducible] noncomputable def ec98938_7285_1_147 :
    Nat :=
  ec98938_7285_1_100 ec98938_7285_1_102

@[reducible] noncomputable def ec98938_7285_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_143

@[reducible] noncomputable def ec98938_7285_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_148

@[reducible] noncomputable def ec98938_7285_1_153 :
    Nat :=
  Nat.add ec98938_7285_1_106 ec98938_7285_1_114

@[reducible] noncomputable def ec98938_7285_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_150

@[reducible] noncomputable def ec98938_7285_1_159 :
    Nat :=
  Nat.add ec98938_7285_1_130 ec98938_7285_1_87

@[reducible] noncomputable def ec98938_7285_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_154

@[reducible] noncomputable def ec98938_7285_1_162 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_150) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_150 (ec98938_7285_1_12 B)

@[reducible] noncomputable def ec98938_7285_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_160

@[reducible] noncomputable def ec98938_7285_1_166 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_22) :=
  fun (s : Nat) ↦ ec98938_7285_1_42 ec98938_7285_1_14 (ec98938_7285_1_141 s)

@[reducible] noncomputable def ec98938_7285_1_167 :
    Nat :=
  Nat.add ec98938_7285_1_117 ec98938_7285_1_122

@[reducible] noncomputable def ec98938_7285_1_169 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_109) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_109 (ec98938_7285_1_124 M)

@[reducible] noncomputable def ec98938_7285_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_95) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_95 ec98938_7285_1_134

@[reducible] noncomputable def ec98938_7285_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_165

@[reducible] noncomputable def ec98938_7285_1_173 :
    Nat :=
  Nat.add ec98938_7285_1_111 ec98938_7285_1_132

@[reducible] noncomputable def ec98938_7285_1_175 :
    Nat :=
  Nat.add ec98938_7285_1_147 ec98938_7285_1_82

@[reducible] noncomputable def ec98938_7285_1_176 :
    Nat :=
  Nat.add ec98938_7285_1_135 ec98938_7285_1_101

@[reducible] noncomputable def ec98938_7285_1_178 :
    Nat :=
  ec98938_7285_1_10 ec98938_7285_1_167

@[reducible] noncomputable def ec98938_7285_1_179 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_22) :=
  fun (s : Nat) ↦ ec98938_7285_1_42 ec98938_7285_1_62 (ec98938_7285_1_141 s)

@[reducible] noncomputable def ec98938_7285_1_180 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) (nat_lit 1)) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) (nat_lit 1) (ec98938_7285_1_163 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100))

@[reducible] noncomputable def ec98938_7285_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_172

@[reducible] noncomputable def ec98938_7285_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_181

@[reducible] noncomputable def ec98938_7285_1_184 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_160) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_160 (ec98938_7285_1_36 M)

@[reducible] noncomputable def ec98938_7285_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7285_1_183

@[reducible] noncomputable def ec98938_7285_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7285_1_183

@[reducible] noncomputable def ec98938_7285_1_189 :
    Nat :=
  ec98938_7285_1_187 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec98938_7285_1_183

@[reducible] noncomputable def ec98938_7285_1_195 :
    Nat :=
  Nat.add ec98938_7285_1_90 ec98938_7285_1_153

@[reducible] noncomputable def ec98938_7285_1_196 :
    Nat :=
  ec98938_7285_1_186 (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_181) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_181 ec98938_7285_1_15

@[reducible] noncomputable def ec98938_7285_1_198 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_9

@[reducible] noncomputable def ec98938_7285_1_199 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_9

@[reducible] noncomputable def ec98938_7285_1_200 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_196

@[reducible] noncomputable def ec98938_7285_1_201 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7285_1_2) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec98938_7285_1_2 (ec98938_7285_1_158 s) (ec98938_7285_1_74 s)

@[reducible] noncomputable def ec98938_7285_1_203 :
    Nat :=
  ec98938_7285_1_10 ec98938_7285_1_195

@[reducible] noncomputable def ec98938_7285_1_204 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_198

@[reducible] noncomputable def ec98938_7285_1_205 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_22

@[reducible] noncomputable def ec98938_7285_1_206 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_22

@[reducible] noncomputable def ec98938_7285_1_207 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_18) :=
  fun (M : Nat) ↦ ec98938_7285_1_43 (ec98938_7285_1_119 M) (ec98938_7285_1_140 M)

@[reducible] noncomputable def ec98938_7285_1_208 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec98938_7285_1_24) :=
  fun (M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec98938_7285_1_24 (ec98938_7285_1_119 M) (ec98938_7285_1_139 M)

@[reducible] noncomputable def ec98938_7285_1_209 :
    Nat :=
  Nat.mul (nat_lit 2) ec98938_7285_1_199

@[reducible] noncomputable def ec98938_7285_1_210 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_49) :=
  fun (s : Nat) ↦ ec98938_7285_1_76 ec98938_7285_1_17 (ec98938_7285_1_166 s)

@[reducible] noncomputable def ec98938_7285_1_211 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_206

@[reducible] noncomputable def ec98938_7285_1_212 :
    Nat :=
  ec98938_7285_1_0 ec98938_7285_1_200

@[reducible] noncomputable def ec98938_7285_1_215 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_49

@[reducible] noncomputable def ec98938_7285_1_217 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7285_1_205

@[reducible] noncomputable def ec98938_7285_1_218 :
    Nat :=
  Nat.add ec98938_7285_1_96 ec98938_7285_1_176

@[reducible] noncomputable def ec98938_7285_1_219 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_49

@[reducible] noncomputable def ec98938_7285_1_222 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_72

@[reducible] noncomputable def ec98938_7285_1_223 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) (ec98938_7285_1_202 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec98938_7285_1_224 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7285_1_215

@[reducible] noncomputable def ec98938_7285_1_225 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (s M : Nat) ↦ ec98938_7285_1_6 (ec98938_7285_1_202 s M) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec98938_7285_1_226 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_72

@[reducible] noncomputable def ec98938_7285_1_227 :
    Nat :=
  Nat.mul (nat_lit 10) ec98938_7285_1_219

@[reducible] noncomputable def ec98938_7285_1_228 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_49) :=
  fun (s : Nat) ↦ ec98938_7285_1_76 ec98938_7285_1_14 (ec98938_7285_1_179 s)

@[reducible] noncomputable def ec98938_7285_1_230 :
    Nat :=
  Nat.add ec98938_7285_1_116 ec98938_7285_1_175

@[reducible] noncomputable def ec98938_7285_1_231 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7285_1_226

@[reducible] noncomputable def ec98938_7285_1_234 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_95

@[reducible] noncomputable def ec98938_7285_1_236 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7285_1_23 (ec98938_7285_1_201 s)

@[reducible] noncomputable def ec98938_7285_1_237 :
    Nat :=
  Nat.mul (nat_lit 10) ec98938_7285_1_222

@[reducible] noncomputable def ec98938_7285_1_238 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_95

@[reducible] noncomputable def ec98938_7285_1_239 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_234

@[reducible] noncomputable def ec98938_7285_1_240 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_109

@[reducible] noncomputable def ec98938_7285_1_241 :
    Nat :=
  Nat.mul (nat_lit 1) ec98938_7285_1_238

@[reducible] noncomputable def ec98938_7285_1_243 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_109

@[reducible] noncomputable def ec98938_7285_1_244 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Nat) ↦ ec98938_7285_1_66 (ec98938_7285_1_207 M)

@[reducible] noncomputable def ec98938_7285_1_249 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec98938_7285_1_44 (ec98938_7285_1_208 M)

@[reducible] noncomputable def ec98938_7285_1_255 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_115

@[reducible] noncomputable def ec98938_7285_1_256 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_115

@[reducible] noncomputable def ec98938_7285_1_262 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_120

@[reducible] noncomputable def ec98938_7285_1_263 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_120

@[reducible] noncomputable def ec98938_7285_1_265 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_128

@[reducible] noncomputable def ec98938_7285_1_266 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_128

@[reducible] noncomputable def ec98938_7285_1_269 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_172) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_172 (ec98938_7285_1_144 s)

@[reducible] noncomputable def ec98938_7285_1_270 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_137

@[reducible] noncomputable def ec98938_7285_1_272 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_137

@[reducible] noncomputable def ec98938_7285_1_273 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_143

@[reducible] noncomputable def ec98938_7285_1_274 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_143

@[reducible] noncomputable def ec98938_7285_1_276 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_148

@[reducible] noncomputable def ec98938_7285_1_277 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_72) :=
  fun (s : Nat) ↦ ec98938_7285_1_88 ec98938_7285_1_17 (ec98938_7285_1_228 s)

@[reducible] noncomputable def ec98938_7285_1_278 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_148

@[reducible] noncomputable def ec98938_7285_1_280 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_148) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_148 (ec98938_7285_1_185 s R)

@[reducible] noncomputable def ec98938_7285_1_281 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_165) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_165 (ec98938_7285_1_161 s)

@[reducible] noncomputable def ec98938_7285_1_282 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_150

@[reducible] noncomputable def ec98938_7285_1_283 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_150

@[reducible] noncomputable def ec98938_7285_1_284 :
    Nat :=
  Nat.add ec98938_7285_1_178 ec98938_7285_1_159

@[reducible] noncomputable def ec98938_7285_1_286 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_154

@[reducible] noncomputable def ec98938_7285_1_287 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_154

@[reducible] noncomputable def ec98938_7285_1_288 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_3) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7285_1_3 (ec98938_7285_1_119 M) (ec98938_7285_1_223 s M)

@[reducible] noncomputable def ec98938_7285_1_289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_1) :=
  fun (s M : Nat) ↦ ec98938_7285_1_25 (ec98938_7285_1_119 M) (ec98938_7285_1_225 s M)

@[reducible] noncomputable def ec98938_7285_1_291 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_160

@[reducible] noncomputable def ec98938_7285_1_293 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_160

@[reducible] noncomputable def ec98938_7285_1_294 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_143) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_143 (ec98938_7285_1_213 s M)

@[reducible] noncomputable def ec98938_7285_1_295 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_165

@[reducible] noncomputable def ec98938_7285_1_296 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_165

@[reducible] noncomputable def ec98938_7285_1_297 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_295

@[reducible] noncomputable def ec98938_7285_1_298 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_172

@[reducible] noncomputable def ec98938_7285_1_299 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_172

@[reducible] noncomputable def ec98938_7285_1_300 :
    Nat :=
  ec98938_7285_1_187 ec98938_7285_1_181

@[reducible] noncomputable def ec98938_7285_1_301 :
    Nat :=
  ec98938_7285_1_186 ec98938_7285_1_181

@[reducible] noncomputable def ec98938_7285_1_303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_120) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_120 (ec98938_7285_1_268 s M)

@[reducible] noncomputable def ec98938_7285_1_304 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_154) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_154 (ec98938_7285_1_221 s)

@[reducible] noncomputable def ec98938_7285_1_306 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_115) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_115 (ec98938_7285_1_285 s M R)

@[reducible] noncomputable def ec98938_7285_1_308 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_72) :=
  fun (s M : Nat) ↦ ec98938_7285_1_88 (ec98938_7285_1_156 s M) (ec98938_7285_1_210 s)

@[reducible] noncomputable def ec98938_7285_1_311 :
    Nat :=
  ec98938_7285_1_211 ec98938_7285_1_198

@[reducible] noncomputable def ec98938_7285_1_312 :
    Nat :=
  ec98938_7285_1_204 ec98938_7285_1_205

@[reducible] noncomputable def ec98938_7285_1_314 :
    Nat :=
  ec98938_7285_1_204 ec98938_7285_1_215

@[reducible] noncomputable def ec98938_7285_1_315 :
    Nat :=
  Nat.add ec98938_7285_1_189 ec98938_7285_1_238

@[reducible] noncomputable def ec98938_7285_1_316 :
    Nat :=
  ec98938_7285_1_211 ec98938_7285_1_224

@[reducible] noncomputable def ec98938_7285_1_317 :
    Nat :=
  ec98938_7285_1_0 ec98938_7285_1_315

@[reducible] noncomputable def ec98938_7285_1_318 :
    Nat :=
  ec98938_7285_1_204 ec98938_7285_1_243

@[reducible] noncomputable def ec98938_7285_1_319 :
    Nat :=
  ec98938_7285_1_239 ec98938_7285_1_215

@[reducible] noncomputable def ec98938_7285_1_320 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_95) :=
  fun (s : Nat) ↦ ec98938_7285_1_170 (ec98938_7285_1_277 s)

@[reducible] noncomputable def ec98938_7285_1_321 :
    Nat :=
  Nat.add ec98938_7285_1_219 ec98938_7285_1_231

@[reducible] noncomputable def ec98938_7285_1_322 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) ec98938_7285_1_11) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) ec98938_7285_1_11 (ec98938_7285_1_264 s M) (ec98938_7285_1_180 s M)

@[reducible] noncomputable def ec98938_7285_1_323 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_20) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7285_1_20 (ec98938_7285_1_145 s M) (ec98938_7285_1_288 s M)

@[reducible] noncomputable def ec98938_7285_1_324 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec98938_7285_1_18) :=
  fun (s M : Nat) ↦ ec98938_7285_1_43 (ec98938_7285_1_145 s M) (ec98938_7285_1_289 s M)

@[reducible] noncomputable def ec98938_7285_1_325 :
    Nat :=
  ec98938_7285_1_239 ec98938_7285_1_226

@[reducible] noncomputable def ec98938_7285_1_326 :
    Nat :=
  ec98938_7285_1_4 ec98938_7285_1_319

@[reducible] noncomputable def ec98938_7285_1_327 :
    Nat :=
  ec98938_7285_1_4 ec98938_7285_1_325

@[reducible] noncomputable def ec98938_7285_1_329 :
    Nat :=
  Nat.add ec98938_7285_1_243 ec98938_7285_1_241

@[reducible] noncomputable def ec98938_7285_1_332 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4100) ec98938_7285_1_28 (ec98938_7285_1_322 s M)

@[reducible] noncomputable def ec98938_7285_1_337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) ↦ ec98938_7285_1_66 (ec98938_7285_1_324 s M)

@[reducible] noncomputable def ec98938_7285_1_340 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) ec98938_7285_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_137) :=
  fun (s M : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec98938_7285_1_137 (ec98938_7285_1_313 s M R)

@[reducible] noncomputable def ec98938_7285_1_341 :
    Nat :=
  Nat.add ec98938_7285_1_262 ec98938_7285_1_266

@[reducible] noncomputable def ec98938_7285_1_342 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_95) :=
  fun (s M : Nat) ↦ ec98938_7285_1_170 (ec98938_7285_1_308 s M)

@[reducible] noncomputable def ec98938_7285_1_343 :
    Nat :=
  Nat.add ec98938_7285_1_209 ec98938_7285_1_299

@[reducible] noncomputable def ec98938_7285_1_344 :
    Nat :=
  Nat.add ec98938_7285_1_256 ec98938_7285_1_282

@[reducible] noncomputable def ec98938_7285_1_345 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_344

@[reducible] noncomputable def ec98938_7285_1_346 :
    Nat :=
  Nat.add ec98938_7285_1_291 ec98938_7285_1_241

@[reducible] noncomputable def ec98938_7285_1_347 :
    Nat :=
  Nat.add ec98938_7285_1_227 ec98938_7285_1_301

@[reducible] noncomputable def ec98938_7285_1_349 :
    Nat :=
  Nat.add ec98938_7285_1_274 ec98938_7285_1_278

@[reducible] noncomputable def ec98938_7285_1_350 :
    Nat :=
  Nat.add ec98938_7285_1_237 ec98938_7285_1_301

@[reducible] noncomputable def ec98938_7285_1_351 :
    Nat :=
  Nat.add ec98938_7285_1_283 ec98938_7285_1_272

@[reducible] noncomputable def ec98938_7285_1_352 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_109) :=
  fun (s M : Nat) ↦ ec98938_7285_1_169 M (ec98938_7285_1_320 s)

@[reducible] noncomputable def ec98938_7285_1_353 :
    Nat :=
  Nat.add ec98938_7285_1_296 ec98938_7285_1_265

@[reducible] noncomputable def ec98938_7285_1_354 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_45) :=
  fun (s M : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec98938_7285_1_45 (ec98938_7285_1_149 s M) (ec98938_7285_1_323 s M)

@[reducible] noncomputable def ec98938_7285_1_355 :
    Nat :=
  Nat.add ec98938_7285_1_287 ec98938_7285_1_293

@[reducible] noncomputable def ec98938_7285_1_356 :
    Nat :=
  Nat.add ec98938_7285_1_217 ec98938_7285_1_317

@[reducible] noncomputable def ec98938_7285_1_358 :
    Nat :=
  Nat.add ec98938_7285_1_222 ec98938_7285_1_318

@[reducible] noncomputable def ec98938_7285_1_362 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec98938_7285_1_69 (ec98938_7285_1_354 s M)

@[reducible] noncomputable def ec98938_7285_1_370 :
    Nat :=
  Nat.add ec98938_7285_1_298 ec98938_7285_1_300

@[reducible] noncomputable def ec98938_7285_1_371 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_109) :=
  fun (s M : Nat) ↦ ec98938_7285_1_169 M (ec98938_7285_1_342 s M)

@[reducible] noncomputable def ec98938_7285_1_372 :
    Nat :=
  ec98938_7285_1_297 ec98938_7285_1_312

@[reducible] noncomputable def ec98938_7285_1_373 :
    Nat :=
  ec98938_7285_1_297 ec98938_7285_1_314

@[reducible] noncomputable def ec98938_7285_1_374 :
    Nat :=
  Nat.add ec98938_7285_1_273 ec98938_7285_1_329

@[reducible] noncomputable def ec98938_7285_1_375 :
    Nat :=
  Nat.add ec98938_7285_1_341 ec98938_7285_1_255

@[reducible] noncomputable def ec98938_7285_1_376 :
    Nat :=
  Nat.add ec98938_7285_1_240 ec98938_7285_1_346

@[reducible] noncomputable def ec98938_7285_1_377 :
    Nat :=
  Nat.add ec98938_7285_1_270 ec98938_7285_1_349

@[reducible] noncomputable def ec98938_7285_1_379 :
    Nat :=
  Nat.add ec98938_7285_1_276 ec98938_7285_1_353

@[reducible] noncomputable def ec98938_7285_1_380 :
    Nat :=
  Nat.add ec98938_7285_1_355 ec98938_7285_1_263

@[reducible] noncomputable def ec98938_7285_1_381 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_115) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_306 s M R (ec98938_7285_1_352 s M)

@[reducible] noncomputable def ec98938_7285_1_382 :
    Nat :=
  Nat.add ec98938_7285_1_317 ec98938_7285_1_343

@[reducible] noncomputable def ec98938_7285_1_383 :
    Nat :=
  Nat.add ec98938_7285_1_347 ec98938_7285_1_316

@[reducible] noncomputable def ec98938_7285_1_384 :
    Nat :=
  Nat.add ec98938_7285_1_370 ec98938_7285_1_286

@[reducible] noncomputable def ec98938_7285_1_388 :
    Nat :=
  Nat.add ec98938_7285_1_376 ec98938_7285_1_212

@[reducible] noncomputable def ec98938_7285_1_389 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_388

@[reducible] noncomputable def ec98938_7285_1_390 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_115) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_306 s M R (ec98938_7285_1_371 s M)

@[reducible] noncomputable def ec98938_7285_1_391 :
    Nat :=
  Nat.add ec98938_7285_1_343 ec98938_7285_1_350

@[reducible] noncomputable def ec98938_7285_1_392 :
    Nat :=
  ec98938_7285_1_345 ec98938_7285_1_351

@[reducible] noncomputable def ec98938_7285_1_393 :
    Nat :=
  Nat.add ec98938_7285_1_311 ec98938_7285_1_375

@[reducible] noncomputable def ec98938_7285_1_394 :
    Nat :=
  Nat.add ec98938_7285_1_326 ec98938_7285_1_372

@[reducible] noncomputable def ec98938_7285_1_395 :
    Nat :=
  Nat.add ec98938_7285_1_327 ec98938_7285_1_373

@[reducible] noncomputable def ec98938_7285_1_396 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_120) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_303 s M (ec98938_7285_1_381 s M R)

@[reducible] noncomputable def ec98938_7285_1_397 :
    Nat :=
  Nat.add ec98938_7285_1_351 ec98938_7285_1_374

@[reducible] noncomputable def ec98938_7285_1_399 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_120) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_303 s M (ec98938_7285_1_390 s M R)

@[reducible] noncomputable def ec98938_7285_1_401 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_128) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_146 R (ec98938_7285_1_396 s M R)

@[reducible] noncomputable def ec98938_7285_1_402 :
    Nat :=
  Nat.add ec98938_7285_1_358 ec98938_7285_1_375

@[reducible] noncomputable def ec98938_7285_1_403 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_128) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_146 R (ec98938_7285_1_399 s M R)

@[reducible] noncomputable def ec98938_7285_1_404 :
    Nat :=
  Nat.add ec98938_7285_1_321 ec98938_7285_1_395

@[reducible] noncomputable def ec98938_7285_1_405 :
    Nat :=
  ec98938_7285_1_389 ec98938_7285_1_356

@[reducible] noncomputable def ec98938_7285_1_406 :
    Nat :=
  Nat.add ec98938_7285_1_377 ec98938_7285_1_380

@[reducible] noncomputable def ec98938_7285_1_407 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_406

@[reducible] noncomputable def ec98938_7285_1_408 :
    Nat :=
  Nat.add ec98938_7285_1_379 ec98938_7285_1_384

@[reducible] noncomputable def ec98938_7285_1_409 :
    Nat → Nat :=
  Nat.add ec98938_7285_1_408

@[reducible] noncomputable def ec98938_7285_1_410 :
    Nat :=
  ec98938_7285_1_345 ec98938_7285_1_397

@[reducible] noncomputable def ec98938_7285_1_412 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_137) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_340 s M R (ec98938_7285_1_401 s M R)

@[reducible] noncomputable def ec98938_7285_1_413 :
    Nat :=
  ec98938_7285_1_389 ec98938_7285_1_382

@[reducible] noncomputable def ec98938_7285_1_414 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_137) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_340 s M R (ec98938_7285_1_403 s M R)

@[reducible] noncomputable def ec98938_7285_1_415 :
    Nat :=
  Nat.add ec98938_7285_1_383 ec98938_7285_1_394

@[reducible] noncomputable def ec98938_7285_1_417 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_143) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_294 s M (ec98938_7285_1_412 s M R)

@[reducible] noncomputable def ec98938_7285_1_418 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_143) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_294 s M (ec98938_7285_1_414 s M R)

@[reducible] noncomputable def ec98938_7285_1_419 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_148) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_280 s R (ec98938_7285_1_417 s M R)

@[reducible] noncomputable def ec98938_7285_1_420 :
    Nat → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_148) :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_280 s R (ec98938_7285_1_418 s M R)

@[reducible] noncomputable def ec98938_7285_1_421 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_162 B (ec98938_7285_1_419 s M R)

@[reducible] noncomputable def ec98938_7285_1_422 :
    Nat :=
  Nat.add ec98938_7285_1_391 ec98938_7285_1_404

@[reducible] noncomputable def ec98938_7285_1_423 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_150) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_162 B (ec98938_7285_1_420 s M R)

@[reducible] noncomputable def ec98938_7285_1_424 :
    Nat :=
  ec98938_7285_1_407 ec98938_7285_1_392

@[reducible] noncomputable def ec98938_7285_1_426 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_154) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_304 s (ec98938_7285_1_421 s M R B)

@[reducible] noncomputable def ec98938_7285_1_427 :
    Nat :=
  ec98938_7285_1_409 ec98938_7285_1_393

@[reducible] noncomputable def ec98938_7285_1_428 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_154) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_304 s (ec98938_7285_1_423 s M R B)

@[reducible] noncomputable def ec98938_7285_1_429 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_160) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_184 M (ec98938_7285_1_426 s M R B)

@[reducible] noncomputable def ec98938_7285_1_430 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_160) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_184 M (ec98938_7285_1_428 s M R B)

@[reducible] noncomputable def ec98938_7285_1_431 :
    Nat :=
  ec98938_7285_1_409 ec98938_7285_1_402

@[reducible] noncomputable def ec98938_7285_1_432 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_165) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_281 s (ec98938_7285_1_429 s M R B)

@[reducible] noncomputable def ec98938_7285_1_433 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_165) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_281 s (ec98938_7285_1_430 s M R B)

@[reducible] noncomputable def ec98938_7285_1_434 :
    Nat :=
  ec98938_7285_1_407 ec98938_7285_1_410

@[reducible] noncomputable def ec98938_7285_1_435 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_172) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_269 s (ec98938_7285_1_432 s M R B)

@[reducible] noncomputable def ec98938_7285_1_436 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_172) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_269 s (ec98938_7285_1_433 s M R B)

@[reducible] noncomputable def ec98938_7285_1_437 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_181) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_197 (ec98938_7285_1_435 s M R B)

@[reducible] noncomputable def ec98938_7285_1_439 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec98938_7285_1_181) :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_197 (ec98938_7285_1_436 s M R B)

@[reducible] noncomputable def ec98938_7285_1_444 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_191 (ec98938_7285_1_437 s M R B)

@[reducible] noncomputable def ec98938_7285_1_456 :
    Nat :=
  Nat.add ec98938_7285_1_413 ec98938_7285_1_415

@[reducible] noncomputable def ec98938_7285_1_458 :
    Nat → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) (R B : Real) ↦ ec98938_7285_1_191 (ec98938_7285_1_439 s M R B)

@[reducible] noncomputable def ec98938_7285_1_473 :
    Nat :=
  Nat.add ec98938_7285_1_405 ec98938_7285_1_422

@[reducible] noncomputable def ec98938_7285_1_475 :
    Nat :=
  Nat.add ec98938_7285_1_431 ec98938_7285_1_424

@[reducible] noncomputable def ec98938_7285_1_476 :
    Nat :=
  Nat.add ec98938_7285_1_427 ec98938_7285_1_434

@[reducible] noncomputable def ec98938_7285_1_774 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s M : Nat) ↦ ec98938_7285_1_362 s M

@[reducible] noncomputable def ec98938_7285_1_778 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_3) :=
  fun (s M : Nat) ↦ ec98938_7285_1_288 s M

@[reducible] noncomputable def ec98938_7285_1_783 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec98938_7285_1_20) :=
  fun (s M : Nat) ↦ ec98938_7285_1_323 s M

@[reducible] noncomputable def ec98938_7285_1_787 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  fun (s M : Nat) ↦ ec98938_7285_1_223 s M

@[reducible] noncomputable def ec98938_7413_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7413_1_2

@[reducible] noncomputable def ec98938_7413_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_0

@[reducible] noncomputable def ec98938_7413_1_12 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7413_1_9

@[reducible] noncomputable def ec98938_7413_1_14 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7413_1_9

@[reducible] noncomputable def ec98938_7413_1_16 :
    Nat :=
  ec98938_7413_1_14 (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_10

@[reducible] noncomputable def ec98938_7413_1_18 :
    Nat :=
  ec98938_7413_1_12 (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_21 :
    Nat :=
  Nat.mul (nat_lit 32) ec98938_7413_1_16

@[reducible] noncomputable def ec98938_7413_1_22 :
    Nat :=
  ec98938_7413_1_12 ec98938_7413_1_2

@[reducible] noncomputable def ec98938_7413_1_23 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) (nat_lit 1) (ec98938_7413_1_6 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132))

@[reducible] noncomputable def ec98938_7413_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_17

@[reducible] noncomputable def ec98938_7413_1_25 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7413_1_18

@[reducible] noncomputable def ec98938_7413_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_24

@[reducible] noncomputable def ec98938_7413_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) (nat_lit 1) ec98938_7413_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80))

@[reducible] noncomputable def ec98938_7413_1_29 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec98938_7413_1_25

@[reducible] noncomputable def ec98938_7413_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_27

@[reducible] noncomputable def ec98938_7413_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_30

@[reducible] noncomputable def ec98938_7413_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_31

@[reducible] noncomputable def ec98938_7413_1_34 :
    Nat :=
  Nat.add ec98938_7413_1_21 ec98938_7413_1_22

@[reducible] noncomputable def ec98938_7413_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_32

@[reducible] noncomputable def ec98938_7413_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_36

@[reducible] noncomputable def ec98938_7413_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7413_1_37

@[reducible] noncomputable def ec98938_7413_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7413_1_37

@[reducible] noncomputable def ec98938_7413_1_41 :
    Nat :=
  ec98938_7413_1_40 (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_42 :
    Nat :=
  ec98938_7413_1_39 (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_0 ec98938_7413_1_20 ec98938_7413_1_28

@[reducible] noncomputable def ec98938_7413_1_44 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_0

@[reducible] noncomputable def ec98938_7413_1_45 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7413_1_42

@[reducible] noncomputable def ec98938_7413_1_46 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_0

@[reducible] noncomputable def ec98938_7413_1_47 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_10

@[reducible] noncomputable def ec98938_7413_1_48 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_10

@[reducible] noncomputable def ec98938_7413_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec98938_7413_1_46

@[reducible] noncomputable def ec98938_7413_1_51 :
    Nat :=
  ec98938_7413_1_3 ec98938_7413_1_45

@[reducible] noncomputable def ec98938_7413_1_53 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_17

@[reducible] noncomputable def ec98938_7413_1_55 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_17

@[reducible] noncomputable def ec98938_7413_1_57 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_24

@[reducible] noncomputable def ec98938_7413_1_58 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_24

@[reducible] noncomputable def ec98938_7413_1_61 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_27

@[reducible] noncomputable def ec98938_7413_1_62 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_27

@[reducible] noncomputable def ec98938_7413_1_63 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_30

@[reducible] noncomputable def ec98938_7413_1_64 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_30

@[reducible] noncomputable def ec98938_7413_1_65 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_31

@[reducible] noncomputable def ec98938_7413_1_66 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_31

@[reducible] noncomputable def ec98938_7413_1_68 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_32

@[reducible] noncomputable def ec98938_7413_1_69 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_32

@[reducible] noncomputable def ec98938_7413_1_71 :
    Nat :=
  ec98938_7413_1_39 ec98938_7413_1_36

@[reducible] noncomputable def ec98938_7413_1_72 :
    Nat :=
  ec98938_7413_1_40 ec98938_7413_1_36

@[reducible] noncomputable def ec98938_7413_1_73 :
    Nat :=
  Nat.mul (nat_lit 5) ec98938_7413_1_72

@[reducible] noncomputable def ec98938_7413_1_74 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec98938_7413_1_2) :=
  fun (s : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec98938_7413_1_2 (ec98938_7413_1_56 s) (ec98938_7413_1_23 s)

@[reducible] noncomputable def ec98938_7413_1_78 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec98938_7413_1_9 (ec98938_7413_1_74 s)

@[reducible] noncomputable def ec98938_7413_1_79 :
    Nat :=
  Nat.add ec98938_7413_1_41 ec98938_7413_1_53

@[reducible] noncomputable def ec98938_7413_1_81 :
    Nat :=
  ec98938_7413_1_3 ec98938_7413_1_79

@[reducible] noncomputable def ec98938_7413_1_82 :
    Nat :=
  Nat.add ec98938_7413_1_58 ec98938_7413_1_47

@[reducible] noncomputable def ec98938_7413_1_83 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_10) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_10 (ec98938_7413_1_54 R) ec98938_7413_1_43

@[reducible] noncomputable def ec98938_7413_1_84 :
    Nat :=
  Nat.add ec98938_7413_1_44 ec98938_7413_1_66

@[reducible] noncomputable def ec98938_7413_1_85 :
    Nat :=
  Nat.add ec98938_7413_1_62 ec98938_7413_1_63

@[reducible] noncomputable def ec98938_7413_1_86 :
    Nat :=
  Nat.add ec98938_7413_1_55 ec98938_7413_1_71

@[reducible] noncomputable def ec98938_7413_1_87 :
    Nat :=
  ec98938_7413_1_3 ec98938_7413_1_86

@[reducible] noncomputable def ec98938_7413_1_88 :
    Nat :=
  Nat.add ec98938_7413_1_64 ec98938_7413_1_71

@[reducible] noncomputable def ec98938_7413_1_89 :
    Nat :=
  Nat.add ec98938_7413_1_65 ec98938_7413_1_68

@[reducible] noncomputable def ec98938_7413_1_90 :
    Nat :=
  Nat.add ec98938_7413_1_73 ec98938_7413_1_69

@[reducible] noncomputable def ec98938_7413_1_91 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_17) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_17 ec98938_7413_1_38 (ec98938_7413_1_83 R)

@[reducible] noncomputable def ec98938_7413_1_92 :
    Nat :=
  Nat.add ec98938_7413_1_84 ec98938_7413_1_51

@[reducible] noncomputable def ec98938_7413_1_93 :
    Nat :=
  Nat.add ec98938_7413_1_85 ec98938_7413_1_57

@[reducible] noncomputable def ec98938_7413_1_94 :
    Nat :=
  Nat.add ec98938_7413_1_48 ec98938_7413_1_88

@[reducible] noncomputable def ec98938_7413_1_95 :
    Nat :=
  Nat.add ec98938_7413_1_89 ec98938_7413_1_61

@[reducible] noncomputable def ec98938_7413_1_96 :
    Nat :=
  Nat.add ec98938_7413_1_81 ec98938_7413_1_90

@[reducible] noncomputable def ec98938_7413_1_97 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_24) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_24 (ec98938_7413_1_70 s R) (ec98938_7413_1_91 R)

@[reducible] noncomputable def ec98938_7413_1_99 :
    Nat :=
  Nat.add ec98938_7413_1_49 ec98938_7413_1_96

@[reducible] noncomputable def ec98938_7413_1_100 :
    Nat :=
  Nat.add ec98938_7413_1_95 ec98938_7413_1_82

@[reducible] noncomputable def ec98938_7413_1_101 :
    Nat :=
  Nat.add ec98938_7413_1_87 ec98938_7413_1_94

@[reducible] noncomputable def ec98938_7413_1_102 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_27) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_27 (ec98938_7413_1_59 s) (ec98938_7413_1_97 s R)

@[reducible] noncomputable def ec98938_7413_1_103 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_30) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_30 (ec98938_7413_1_1 R) (ec98938_7413_1_102 s R)

@[reducible] noncomputable def ec98938_7413_1_104 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_31) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_31 (ec98938_7413_1_11 s) (ec98938_7413_1_103 s R)

@[reducible] noncomputable def ec98938_7413_1_105 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_32) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_32 ec98938_7413_1_5 (ec98938_7413_1_104 s R)

@[reducible] noncomputable def ec98938_7413_1_106 :
    Nat :=
  Nat.add ec98938_7413_1_92 ec98938_7413_1_99

@[reducible] noncomputable def ec98938_7413_1_107 :
    Nat :=
  Nat.add ec98938_7413_1_93 ec98938_7413_1_100

@[reducible] noncomputable def ec98938_7413_1_108 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_36) :=
  fun (s : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) ec98938_7413_1_36 ec98938_7413_1_7 (ec98938_7413_1_105 s R)

@[reducible] noncomputable def ec98938_7413_1_113 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)

@[reducible] noncomputable def ec98938_7413_1_120 :
    Nat :=
  Nat.add ec98938_7413_1_101 ec98938_7413_1_107

@[reducible] noncomputable def ec98938_7413_1_142 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_24) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_97 s R

@[reducible] noncomputable def ec98938_7413_1_151 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) ec98938_7413_1_27) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_102 s R

@[reducible] noncomputable def ec98938_7413_1_156 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_113 s R

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_TwoStageTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Network of two-stage transports

`Network` stores the transports and estimates needed to make
`TransportPrice.Data` for given probes. The first transport expands from
initial to hub mask law. Each second transport realizes one central
shift on the hub mask law. Importantly the first transport is shared
exactly between all labels (and also between all channels).
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K]

/-- Two-stage transport data at the given sizes and target shifts.
`q` is the interpolation parameter. -/
structure Network (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) where
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ σ.B
  plus_log : log (Fintype.card Plus) ≤ σ.cmask * σ.B
  start : Minus → G d (𝓞 K)
  hub : Plus → G d (𝓞 K)
  via : Matrix D D (𝓞 K)
  leg : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  feeStart : ℝ
  feeHub : Fin σ.N → ℝ
  via_good : _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Good K P (start ∘ minus) (hub ∘ plus) via feeStart (exp (-σ.lam * σ.B))
  leg_good (i j) : _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Good K P (hub ∘ plus) (fun x => hub (plus x) * central d (y i j))
    (leg i j) (feeHub i) (exp (-σ.kappa * σ.B))
  cheap (i) : feeHub i + feeStart ≤ σ.zeta * σ.gamma / 4 * q * H i

attribute [instance] Network.fin Network.side Network.finMinus Network.finPlus
  Network.sideMinus Network.sidePlus

/-- Networks of polynomial size at all large `q`, for all strong packets. -/
def Connected (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (shape : Shape d s) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape σ.a q →
    ∃ n : Network σ H y P q, Fintype.card n.D ≤ q ^ e

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Lists
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite obstruction for lists over number fields

A form of Main `thm:fo` for use in the linear forms argument. Like
`ABC.finite_obstruction` from the WJ formalization this incorporates
explicit thresholds (e.g., Witt length at least 10⁶) and uses WJ's
special pattern `ABC.Scale` of degrees, radii, savings, list lengths,
separations, etc., rather than arbitrary input constants.

The crucial differences from WJ are the algebraic inputs and field cost.
Here they are integral as needed in the application; we bound their house
rather than height. Each list entry may use its own field and cost. There
is no cap on their degrees. For convenience we work with `B_u` directly
rather than the inf over generator boxes, and require a common field for
probing and reduction.

Also, as in WJ:

* `K` need not be totally imaginary.
* No unramified-reduction hypothesis is needed. Here reduction
  is axiomatized by a ring map into the Witt ring.
* Alternative row blocks need only be disjoint from the first; we do
  not assume full rank (the needed rank is a consequence).
* Arbitrarily large `T` suffice, given uniform polynomial growth.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

/-- Polynomial certificates as in Main `eq:fo-cert`. -/
def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red

/-- The incompatibility at fixed choices of parameters. -/
def NoList (σ : Scale) (s : ℕ) [NeZero s] (u : ℝ) (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
      C * cost u L ≤ H i) →
    ¬ GivesProbes σ s z H

/-- The finite obstruction. We can fix the local saving rate and degree and
radius factors through `S` before the high digit parameter `k`, which we can
itself fix before the number of channels and the list length. -/
def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
    ∀ u : ℝ, 0 < u →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s u k Axis

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Robustness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter

/-- Given polarization and sufficient jet radius, a packet robustly
decodes probes with certificates. -/
def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))

/-- For any block shape and aperture, packet systems with robust decoding
and horizontal interpolation exist for all sufficiently large `q`. -/
def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_TransportPrice_Endpoint
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint of transport, starting point of the price argument

Variant of the statement in `assembly:data`, `assembly:impossible`
of *Witt jets, the abc conjecture, and uniform heights on marked curves*.
Here:

* parameters are specialized to master-scale choices;
* arbitrary number fields are allowed (in universe 0 to match the price
  library; this suffices for abc);
* transport matrices are over the ring of integers of the probe field and we bound their archimedean
  entries in each channel;
* at arbitrarily large primes we require residue data, including a
  reduction homomorphism to the prime field (no unramified hypothesis);
* the robust decoder is expressed and used in a matrix identity form;
* split error ranks are expressed using vertical concatenation for the
  common-kernel requirement;
* needed probe rank is derived, not hypothesized;
* the initial-height condition (put here on every height, harmless since
  heights are increasing) uses a denominator also including log probe
  column dimension (bounded by log probe row dimension under full column rank).

The obstruction is stated separately as the proposition `NoTransport`.
It is this variant we use on the route to Theorems A-C here; we aren't claiming
to have derived `assembly:impossible` in full generality from it.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

/-- Fixed characteristic-zero data. -/
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
  /-- Transport coordinates, row or column. -/
  D : Type
  /-- Input masks. -/
  Minus : Type
  /-- Output masks. -/
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  /-- Transport on one channel at one label. -/
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

attribute [instance] finD decD inhD finMinus decMinus inhMinus finPlus decPlus inhPlus

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Residue evidence at a single prime. -/
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  /-- Ambient space coordinates. -/
  V : Type
  /-- Packet coordinates. -/
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

attribute [instance] Residue.finV Residue.finB Residue.decV Residue.decB Residue.inhV Residue.inhB

variable (d : Data K σ)

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

/-- Heights sufficiently large relative to dimensions. -/
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

/-- Proposition: incompatibility of transport and saving. -/
def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Incompatibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clash

Given signs and assuming connectivity for the signed shifts,
`GivesProbes` would violate tensor price. We build the
characteristic-zero data thanks to the estimated cost for composed
transport. Then we get decodability as the aspects, split and decoding
can be obtained at any sufficiently large prime supplied with
certificates.

This clashes with `NoTransport` as soon as we're tall enough.
To arrange this, we take `T` large enough that it's possible to select
a sufficiently large compatible `q` and also that probe heights beat
dimensions.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt NumberField
open HorizontalPacket Filter Real OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)

variable {σ : Scale} {K : Type} [Field K] [NumberField K]

variable {s d : ℕ} [NeZero s] [NeZero d] {Axis : Type} [Fintype Axis]
  {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
  {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
  {shape : Shape d s}

section

variable {T q : ℕ} {P : Families d s}
  (net : Network σ H y P q) (fit : Fits σ T q)
  (probes : ProbeData K σ) (scaled : ∀ i, probes.h i = T * H i) (hH : ∀ i, 1 ≤ H i)

open Classical in
/-- Build characteristic-zero data. Parameters: network, compatibility
`fit` of T and q, probes, height scaling, and input height lower bound. -/
def build : TransportPrice.Data K σ where
  toProbeData := probes
  D := net.D
  Minus := net.Minus
  Plus := net.Plus
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.minus_log
  size_plus := net.plus_log
  R i j := net.leg i j * net.via
  det_ne i j := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
  small i j y' x v := by
    refine (((net.leg_good i j).row.mul net.via_good.row).entry_le v y' x).trans ?_
    rw [scaled, exp_le_exp]
    apply (net.cheap i).trans
    have := σ.n_pos
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = σ.zeta * (σ.gamma * σ.n * q * H i) := by ring
      _ ≤ _ := by
        gcongr
        · exact σ.zeta_pos.le
        · exact zero_le_one.trans (hH i)
        · exact fit.lo

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Synchronization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronization

Reduce connectivity to shuttle availability for the two individual
stages. Use product lengths as in Main.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero s] {K : Type} [Field K]

/-- Shuttle of polynomial length at all large `q`. -/
def Served (shape : Shape d s) (a : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → G d (𝓞 K)) (y : κ → G d (𝓞 K))
    (fee : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape a q →
    ∃ D ≤ q ^ e, _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Shuttle K P x y (fee q) ℓ D

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Coordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and weights on the normal-form space

A slot specifies a Witt-vector coordinate on an upper
triangular entry, limited by that entry's jump (not step).
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (Root)

variable {d s : ℕ} {B : Shape d s}

/-- Coordinate of normal-form space. -/
@[ext] structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq

instance instFintypeSlot : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Slot on the central entry. -/
def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩

/-- Weight used to measure orders of jets. -/
def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val

/-- Weight used to measure degrees. -/
def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v

/-- Monomial basis of the space dual to the decoder's ambient space. -/
abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}

/-- Indices for low jets and monomial test functionals. -/
abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Cosets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cosets and normal forms

With block jumps instead of singleton steps.

Suppose the unitriangular entries are length-`s` Witt vectors over a ring `R`. Distinguish:

* `IsL` — exposed part; jump-`n` entries have slots `< n`.
* `IsH` — hidden part; jump-`n` entries have slots `≥ n`.

The normal form description has two key aspects:

* `g = l*h` factors uniquely in that order; the first factor `N B g`
  is exposed; the second factor is hidden.
* Over `R` of characteristic `p`, multiplying on the right by any hidden
  matrix preserves `N` (`N_mul_right`).

This file proves both, plus functoriality. We also give coordinates
(`Slot`, `cell`) on the exposed locus. Weight estimates follow in another file.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi )

variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

variable {B : Shape d s} {l h : G d (W p s R)}

section

/-- Exposed: upper entries supported in slots below their jump. -/
def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0

/-- Hidden: upper entries supported in slots starting at their jump. -/
def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)

end

/-! ## Factorization -/

/-- The vector to be split at root `r`, computed recursively in the step.
The sum corrects for multiplication contributions along paths `i<k<j`. -/
def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

/-- Normal form: the first factor. -/
def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)

/-- Second factor. -/
def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)

/-! ## Coordinates -/

/-- Read all exposed slots (directly on a matrix, without normalizing). -/
@[expose] def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx

/-- Form an exposed matrix. -/
def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_NormalForm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal-form space interface for packets

The coordinates before translation are the variables indexed by `Slot`,
including `centerVar`. For each unitriangular group element require a
translated generic point, unitriangular in Carnot degree.
Additionally require

* access to the central coordinates after undoing a mask;
* paths for horizontal polynomial curves, with change of increment preserving
  through-weight jet equalities.

We anchor each path at a prescribed Witt parameter rather than
appealing separately to independence from a choice of lift.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}

/-- Central vector of the generic point. -/
def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)

/-- Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  /-- Point obtained by translating generic normal coordinates. -/
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)

  /-- Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  /-- Reading the center after undoing a mask. -/
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  /-- Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_WeightComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing the weights

Small weight ≤ Carnot weight ≤ `d` × small weight.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Finsupp OAI.NumberTheory.ABC.Witt

open OAI.NumberTheory.ABC.Decoder (Root degreeBox)

variable {d s : ℕ} {B : Shape d s} (p : ℕ)

theorem smallWt_nonneg (v : Slot B) : 0 ≤ smallWt p v := by unfold smallWt; positivity

theorem smallWt_le_carnot (v : Slot B) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)

theorem carnot_le (v : Slot B) : carnot p v ≤ d * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)

theorem weight_carnot_le (m : Slot B →₀ ℕ) :
    weight (carnot p) m ≤ d * weight (smallWt p) m := by
  rw [← weight_smul]
  exact weight_mono (fun v => carnot_le p v) m

variable {p} {q : ℕ} {a : ℝ}

theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p B q a) :
    weight (carnot p) m.val ≤ (d:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (d:ℝ) ≤ d^2 := by exact_mod_cast show d ≤ d^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs

/-- Aperture indices lie in the ambient set. -/
def Aperture.embed (ha : a ≤ 1) : Aperture p B q a ↪ Ambient p B q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p B q => v.val) h)

@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p B q a) :
    (Aperture.embed ha m).val = m.val := rfl

instance instNonemptyAmbient : Nonempty (Ambient p B q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩

variable (p) [Fact p.Prime]

theorem one_le_smallWt (v : Slot B) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

theorem one_le_carnot (v : Slot B) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)

instance instFintypeAmbient : Fintype (Ambient p B q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective

instance instFintypeAperture : Fintype (Aperture p B q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_OrbitFrame
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface between an orbit and the decoder

A frame picks a section of the common projection for each mask. Its defining
property `liftAmbient` tracks how to write functionals as combinations of
translated coefficient functionals. This is used at both ordinary channels
(where the input comes from the section) and unrestricted channels.
-/

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC MvPolynomial

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]

/-- Rows indexed by ambient test monomials, columns by translated coefficient
functionals. -/
def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

/-- Projection selecting the common test coordinates. -/
def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  /-- Any input can be written in translated coefficients. For the section,
  this uses only coefficients in the prescribed aperture. -/
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_ProbeIdentities
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading probe identities from jets on a product of orbits

The input packets factor through coefficient rows by `liftAmbient`.
A used joint coefficient only spends the aperture in a good channel,
and at most the ambient Carnot cutoff in a bad channel. This is
the weight bound `joint_budget`. The test monomials from the
projection are cheap in Carnot degree since they lie in the aperture.
Hence the inflation correctness criterion applies to probe residuals
of small per-channel degree and high order at packet centers.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (inflate testMonomial joint inBlocks )
open OAI.NumberTheory.ABC.Decoder
  (curry_joinAddEquiv joinAddEquiv_curry )
open OAI.NumberTheory.ABC Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {d s p q n : ℕ} {B : Shape d s} {a : ℝ}

/-- Per-channel Carnot weight. -/
def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot B) : ℝ :=
  if x.1 = i then carnot p x.2 else 0

variable [Fact p.Prime] [NeZero d] [NeZero s] {o : Orbit p B}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

/-- A per-channel degree bound and a jet vanishing condition. -/
def Residual (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot B) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Polarization
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer polarized certificates to a product of orbits

The transfer operator `T` first polarizes (channels encoded by `A`),
then substitutes for each channel the central vector after undoing
the mask (`Orbit.center`). It is linear and preserves constants.
It carries jet vanishing at the input to the degree and order
bounds needed for `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (central inBlocks )
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar

variable {d n p s q : ℕ} {B : Shape d s} [Fact p.Prime]

local notation "Out" => MvPolynomial (Fin n × Slot B) (ZMod p)
local notation "WC" => W p s (MvPolynomial (Slot B) (ZMod p))

def combine (θ : Fin n → WC) (i : Fin n) : W p s Out :=
  W.map (rename (Prod.mk i)) (θ i)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Decoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust decoding

Apply the transfer operator to each entry of the certificate;
it is linear and preserves constants, so probe differences and
identity comparison satisfy the required residual conditions.
Combine `exists_transfer` and `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC (HasCert)
open OAI.NumberTheory.ABC.Decoder (central HasDecode inflate)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → W p s (ZMod p)}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}

local notation "Out" => MvPolynomial (Fin n × Slot B) (ZMod p)

/-- Product with a probe is the target constant matrix up to residuals. -/
def Reads (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Row Out) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e0 e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e0 e - C (Y e0 e))

def centers (A : Fin n → σ → ℤ) (z : L → σ → W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : L) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Frames
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing frames

At a mask `g`, a coefficient functional takes a test polynomial, translates
it by `g`, and reads off a particular coefficient. The packet spans these
functionals over the aperture. The coefficient functionals on the (larger)
ambient index set form a basis by unitriangularity in the Carnot weight.
On restricting both functionals and tests to the aperture, unitriangularity
still holds; hence a frame exists, with each column belonging to the packet.
-/

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit

open MvPolynomial

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)

/-- A coefficient functional after translating by a mask. -/
def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m

/-- Packet of coefficient functionals, at a given aperture. -/
def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)

open Matrix

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Interpolation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on horizontal curves

The orbit data supply a polynomial path anchored at a chosen Witt parameter on the
curve, with degree control in the Carnot grading and changes of increment
controlled for small weight. Extracting an increment coefficient thus gives
a polynomial section with Taylor coefficients landing in enlarged packets.
We finally lower its degree by a power of Frobenius.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit

open OAI.NumberTheory.ABC MvPolynomial Witt

open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G )

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)

variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))

def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Weights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weight estimates for the normal form

Entries lie in the Witt ring of a polynomial ring in auxiliary variables
of assigned weights. We need estimates of two kinds (cf. "Normal form" of WJ §6):

* upper bounds (Carnot degree), depending on the step;
* lower bounds (small weight), independent of step; preserved even by
  conjugation with arbitrary matrices, assuming nonnegative weights.

Both estimates for the normal form follow from a single recursion in
the step, allowing signed weights.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)

variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]

/-- In step `n`, slot `j`: degree ≤ `D n p^j`. -/
def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)

/-- In each step, slot `j`: every monomial has weight ≥ `p^j`.
The matrix acts as an infinitesimal increment. -/
def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)

variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}

variable {x : Slot B → MvPolynomial σ R}

/-! ## Carnot degree -/

/-! ## Small weight -/

/-- Ideal characterizing smallness by triviality in the quotient. -/
def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) where
  carrier := {y | WLow w 1 y}
  add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_PolynomialTranslates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial translates of the normal-form cell

We verify `Orbit` using normal forms `N`. Functoriality allows us
to compute polynomial substitutions by specializing group operations.
Weights give the degree estimate as well as application to decoding
at the center (`center`). Two one-parameter arguments give the
other properties:

* `tri`: deform the translating element to the identity along a dilation.
  With the parameter included, we still have bounded Carnot degree.
* `curve`: vary the translating element along a horizontal curve. Anchor it
  at a prescribed Witt value. Around any other Witt value the mismatch to a
  standard small step is hidden, so we shift it into the increment by
  conjugation.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
namespace NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot

variable {p d s : ℕ} [Fact p.Prime] (B : Shape d s)
variable {σ τ : Type} {w : σ → ℝ}

/-! ## The translates -/

/-- Translate the generic cell point by a fixed group element. -/
def translate (g : Reduct d s p) : G d (W p s (MvPolynomial (Slot B) (ZMod p))) :=
  N B (Unitriangular.map (W.map C) g * cell (B := B) p X)

def point (g : Reduct d s p) : Slot B → MvPolynomial (Slot B) (ZMod p) :=
  coords B (translate B g)

/-! ## Following a horizontal curve -/

open Polynomial (eval₂RingHom evalRingHom)

def run (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :=
  Unitriangular.map (eval₂RingHom (W.map C) z) g

end NormalForm

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Substitution
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JointRadical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

open scoped Classical in
/-- One value-group step at finite places where some entry reduces to
zero, one or infinity; zero otherwise. -/
@[expose] def jointRad (z : ι → K) (v : Place K) : ℝ :=
  if ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1 then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_LocalLoss
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local terms for the linear forms estimate

With the absolute value convention extending the usual absolute values
of ℚ (so local contributions need local-degree weights).
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Fintype (card)

variable {K α γ : Type} [Field K] [NumberField K]

/-- Local term λ. Nonnegative for a finite tuple with nonzero entries. -/
@[expose] def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Real NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [DecidableEq β]
    {K : Type} [Field K] [NumberField K]

/-- Probe savings for one tuple. -/
structure HasSavings (T J : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  upper : ∀ b (v : Place K) i m,
    v.abv (F.S T J z b i m).val ≤ exp (arch v (3 * (T * H)))
  saving : ∃ f : Place K → ℝ, Light f ∧ mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
    ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ exp (f v)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Matching
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]

/-- Local splitting specification. -/
structure Splits (E : ℕ) (r : τ → γ → ℕ) (a : γ → K)
    (v : Place K) (D : τ → ℝ) : Prop where
  nonneg (e) : 0 ≤ D e
  budget : ∑ e, D e ≤ localRad a v + (∑ j, lam a v j) / E
  split (j) : ∑ e, r e j * D e = lam a v j

/-- Digit size and local splitting with factor bounds.

Here H is to be projective height of `a`. We require the factors to be
small by the losses D, relative to budgets funded by digit-lengths. -/
structure Matches {E k : ℕ} (F : ProbePlan idx τ σ E k)
    (a : γ → K) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  small : ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (pad E k H 3)
  factors : ∀ v : Place K, ∃ D, Splits E F.mult a v D ∧ ∀ e,
    v.abv (MvPolynomial.aeval z (F.g e)).val ≤
      Real.exp (arch v (F.len e * pad E k H 2) - D e)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Recovery
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith Gauge OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type}

variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

/-- A crude constant for absorbing ℓ¹ norms. -/
def toll : ℝ := 2 + ∑ e, ‖F.g e‖

structure Paid (H : ℝ) : Prop where
  emin : 4 ≤ E
  kmin : E ≤ k
  height : 0 ≤ H
  absorbs : F.toll ≤ slack E k H

variable {K : Type} [Field K] [NumberField K]

namespace Recovery

def normInf (v : InfinitePlace K) : RingSeminorm (𝓞 K) where
  toFun a := v (a : K)
  map_zero' := map_zero v
  add_le' a b := (Place.inf v).abv.add_le (a : K) (b : K)
  neg' a := (Place.inf v).abv.map_neg (a : K)
  mul_le' a b := (map_mul v (a : K) (b : K)).le

end Recovery
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_TransportPrice_StackTensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D

/-- M holds tag (label and alternative), transport row and probe column. -/
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

/-- Masks at A, transport column at L, M leg as above, masks at T. -/
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

/-- Indices of a stack. Keep probe row at T as well. -/
abbrev X := d.Base × d.Row

def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

/-- A probe contribution inserted into each tag. -/
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

/-- Stack at M. Coefficients vanish unless the masks match; on matching
masks they are transport coefficient times probe contribution. -/
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0

/-- Differences from the first probe, stacked over the first j labels. -/
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

/-- Singleton tag at a given target and the first alternative. -/
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

/-- Tensor accumulating probe differences. -/
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

/-- Tensor holding the first probe at the target. -/
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

/-- Reference price: mask wires AL and MT, transport wire LM,
and probe-row wire MT (here use row rather than column dimension). -/
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

/-! ## Basic lemmas -/

/-- Identity transport matrices, to import some layout / size
calculations which don't use the matrices. -/
def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toProbeData.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_TransportPrice_DistinguishedTerm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for the distinguished position

Variant of the coupon bound of §11.3 of [WJ].
In the estimates of absolute values we describe bounds
on log sizes as "costs" (distinct from tensor price). We bound absolute
values at each place directly since the transport entries are integral;
this simplifies the average-smallness bookkeeping relative to
`stack:old` in the paper. The steps:

* Coupon with a distinguished **difference**: one layout-local
  restriction gives the requisite upper bound on price.
* Coupon with a distinguished **probe**: bound its absolute values.
* The number of entries in coupon layouts: choosing the threshold.
* For the distinguished **first probe**, apply the placewise choice
  rule, with decomposition as difference + small probe at each place.
* Pigeonhole the target label.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Data

section

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

local notation "extendK" => algebraMap (𝓞 K) K

/-- A distinguished probe centered in the first-alternative block.
Specializes to (the image of) C with a = first. -/
def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  extendK ∘ d.stack (d.spike i (d.probe i a))

/-! ## Cost of differences -/

/-! ## Absolute values -/

/-! ## Applying the rule -/

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_TransportPrice_Tail
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Saving on the stacked tail ([WJ] Section 12.1)

This bounds the price by applying the rectangle lemma with the rank bounds
on the two cuts, using the common master-scale choices.

The horizontal log-rank estimate pays:
* the log sizes of the multi-channel transport and packet input legs;
* a signed adjustment: overhead of at most 2 per channel for the patterns,
  with a saving of S^185/2 per channel in each pattern.

For the vertical log-rank we pay for the label and both mask tuples.
We budget a large amount for this, but to compute the price we multiply it by 1/S^40,
the short side. The resulting term is of order only S^180 per channel.
Thus a substantial net saving survives even after accounting for
the packet aspect ratio (in the cost of moving legs).
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding Data
open Fintype (card)
open Real (log exp)

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_TransportPrice_UniformBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Benchmark interval condition for a stack over the ring of integers. -/
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_UniformBoundOfObstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix

namespace Assembly

variable {α β γ τ σ : Type} {idx : β → α → γ}
variable [Fintype α] [DecidableEq α] {E k s T₀ : ℕ} {ρ u : ℝ}
variable {base : β} {M : β → (Matrix α α ℤ)ˣ} {Q : MvPolynomial α ℚ}

/-! ### Choosing parameters for the obstruction -/

/-- At given `k`, can get an obstruction with large channel
count and other scale parameters as needed. -/
def Available (b E s : ℕ) [NeZero s] (ρ u : ℝ) (k : ℕ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (ratio : ℝ),
    ∃ c : OAI.NumberTheory.ABC.Scale, b ≤ c.S ∧ (s : ℝ) + 3 ≤ c.Cstar ∧ c.rho ≤ ρ ∧
      c.zeta ≤ 1 / E ∧ ratio ≤ c.n ∧ FiniteObstruction.NoList c s u k σ

/-! ### The basis relations and exceptional equations -/

/-- Predicate on equations modulo primes, fed to descent. -/
def good (M : β → (Matrix α α ℤ)ˣ)
    (E s T₀ : ℕ) [NeZero s] (ρ : ℝ) (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial α (ZMod p)) : Prop :=
  JetCount.Avoids E T₀ (frame (W p s (ZMod p)) ∘ M) ρ P

section
variable [Nonempty α] [Fintype β] [DecidableEq β] [Nontrivial β]
variable [Fintype τ] [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable [NeZero s]

/-! ### Uniform bound for one plan -/

/-- One candidate label at relative height at least `C`. -/
def Label (F : ProbePlan idx τ σ E k)
    (base : β) (M : β → (Matrix α α ℤ)ˣ) (Q : MvPolynomial α ℚ)
    (ρ u C H : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (y : σ → 𝓞 L),
    C * cost u L ≤ H ∧
    ProbePlan.Modest k H y ∧
    (∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ H y) ∧
    (∀ b, (frame _ (M b)).val *ᵥ (F.val y ∘ idx b) = F.val y ∘ idx base) ∧
    aeval (fun j => (F.val y (idx base j)).val) Q ≠ 0

end

/-! ### Assembly -/

end Assembly

open _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.Assembly

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Compactness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

abbrev Site (s : Stage) := Σ i, Place (s.F i)

end

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end


