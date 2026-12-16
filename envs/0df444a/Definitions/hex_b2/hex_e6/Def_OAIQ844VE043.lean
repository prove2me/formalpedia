-- Prove2me | Definitions.hex_b2.hex_e6.Def_OAIQ844VE043
-- name    : OAIQ844VE043
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:56:46.247239+00:00
-- url     : https://prove2.me/theorems/b2e6f197-6b73-5639-aea6-41d9d0c71df1
-- title:
--   Definitions bundle OAIQ844VE043 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 689 declarations of OpenAI's Lean: 172 definitions, 18 inductive types or structures, 27 instances and 472 theorems. The definitions and types are `AlgebraicGeometry.Scheme.Hom.derivRaw`, `AlgebraicGeometry.Scheme.Hom.mapFn`, `AlgebraicGeometry.Scheme.Hom.resTrdeg`, `AlgebraicGeometry.Scheme.Hom.spFn`, `AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup.baseChangeMap`, `AlgebraicGeometry.Scheme.IdealSheafData.Splitting`, `AlgebraicGeometry.Scheme.atGen`, `AlgebraicGeometry.Scheme.pt.evalFn`, `AlgebraicGeometry.Scheme.ptFn`, `AlgebraicGeometry.Scheme.toFn`, `AlgebraicGeometry.Sp.osEquiv`, `OAI.NumberTheory.Transcendence.AbSh.Arrow`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.comp`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.const`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.d0`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.id`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.liftSub`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.ofHom`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.restrict`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.sky`, `OAI.NumberTheory.Transcendence.AbSh.D0`, `OAI.NumberTheory.Transcendence.AbSh.Hom.arrow`, `OAI.NumberTheory.Transcendence.AbSh.Hom.comp`, `OAI.NumberTheory.Transcendence.AbSh.Hom.d0`, `OAI.NumberTheory.Transcendence.AbSh.Hom.id`, `OAI.NumberTheory.Transcendence.AbSh.Hom.kernel`, `OAI.NumberTheory.Transcendence.AbSh.IsOpenSub`, `OAI.NumberTheory.Transcendence.AbSh.Subgroups`, `OAI.NumberTheory.Transcendence.AbSh.sky`, `OAI.NumberTheory.Transcendence.AbSh.sub`, `OAI.NumberTheory.Transcendence.AbSh.subtype`, `OAI.NumberTheory.Transcendence.CDGASh`, `OAI.NumberTheory.Transcendence.CDGASh.Arrow`, `OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp`, `OAI.NumberTheory.Transcendence.CDGASh.Arrow.id`, `OAI.NumberTheory.Transcendence.CDGASh.Hom`, `OAI.NumberTheory.Transcendence.CDGASh.Map`, `OAI.NumberTheory.Transcendence.CDGASh.Map.app'`, `OAI.NumberTheory.Transcendence.CDGASh.Map.arrow`, `OAI.NumberTheory.Transcendence.CDGASh.Map.comp` and 150 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_CDGASh_Coalgebra`, `Transcendence_Deep_CDGASh_Defs`, `Transcendence_Deep_CDGA_Eps`, `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Basic`, `Transcendence_Deep_Comonad_Finite`, `Transcendence_Deep_Comonad_Geom`, `Transcendence_Deep_Frob_Scheme`, `Transcendence_Deep_TraySh_PLDiagram`, `Transcendence_Deep_TraySh_PLDiagramGeom`, `Transcendence_Geo_Blowup_AffineSpace`, `Transcendence_Geo_Blowup_Basic`, `Transcendence_Geo_Blowup_Construction`, `Transcendence_Geo_Blowup_Dim`, `Transcendence_Geo_Blowup_Projective`, `Transcendence_Geo_Blowup_Smooth`, `Transcendence_Geo_Cx_Tower`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Ideal_Decompose`, `Transcendence_Geo_Ideal_FG`, `Transcendence_Geo_Ideal_Point`, `Transcendence_Geo_Log_AssocSh`, `Transcendence_Geo_Log_Chart`, `Transcendence_Geo_Log_DiffSh`, `Transcendence_Geo_Log_Forms`, `Transcendence_Geo_Log_FormsSh`, `Transcendence_Geo_Log_LogSch`, `Transcendence_Geo_Log_PrelogSh`, `Transcendence_Geo_ModSh_BC`, `Transcendence_Geo_ModSh_Coact`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Proj_Ample`, `Transcendence_Geo_Proj_AmplePowers`, `Transcendence_Geo_Proj_UnitOpen`, `Transcendence_Geo_Proj_VeryAmple`, `Transcendence_Geo_Scheme_Sheaf`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Criterion`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_DimensionSmooth`, `Transcendence_Geo_Smooth_Lift`, `Transcendence_Geo_Smooth_Rdim`, `Transcendence_Geo_Smooth_RegularSmooth`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_SNCBasic`, `Transcendence_Geo_Smooth_SNCExponent`, `Transcendence_Geo_Smooth_Split`, `Transcendence_Geo_Smooth_Tangent`, `Transcendence_Geo_Smooth_TangentDefs`, `Transcendence_Geo_Topos_AbArrow`, `Transcendence_Geo_Topos_GIter`, `Transcendence_Geo_Topos_Step`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Vojta_Geometry_Scheme_FunctionField`, `Vojta_Geometry_Scheme_FunctionFieldExtension`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE018`, `OAIQ844VE019`, `OAIQ844VE020` and `OAIQ844VE024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE073`, `OAIQ844VE076`, `OAIQ844VE077`, `OAIQ844VE080`, `OAIQ844VE081`, `OAIQ844VE085` and `OAIQ844VE100`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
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
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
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
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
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
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_31.hex_b1.Def_OAIQ844VE018
import Definitions.hex_d9.hex_1f.Def_OAIQ844VE019
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
import Definitions.hex_92.hex_3b.Def_OAIQ844VE024

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.regOn_univ _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Germs of arbitrary sections

For a site with points and a family `A` indexed by its points, `G A` is the
family of germs of arbitrary sections of `A`. This is the comonad of the
Godement resolution. Its coalgebras are sheaves.

This file develops the elementary germ calculus and comonad operations.

* `Site.G A`, `germ`, `lift` invariant under restriction,
  elimination via `inductionOn` (also subscripts `₂`, `₃`, `₄` for tuples).
* `map`, `map₂`, `global`, `pair`, `Pred` (germ of a relation).
* `extract`, `dup` and comonad identities.
* `Sheets.coact`, `Sheets.ofCoalgebra` are mutually inverse.
* `Sheets.map_iff_coact`: sheaf maps = coalgebra homs.
* `Site.G.sheets`: right adjoint of stalks (`skyEquiv`).

One use is constructing new sheaves whose stalks are defined by some universal
property in a finitary algebraic category (e.g. tensor product):
`G` preserves the algebraic structure, so `coact` and its laws are induced by
the universal property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v

variable {S : Site.{u}} {A : S.pt → Type v}

open Site (G)

namespace Sheets

variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}

theorem isCoaction_coact (a : Sheets A) : G.IsCoaction a.coact :=
  ⟨a.extract_coact, a.dup_coact⟩

end Sheets

/-! ## Coinduced sheaves -/

namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}

theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])

theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)

end Site.G
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.regOn_univ _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

section
variable [∀ q, SMul (R q) (A q)]

theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm

end

instance instCommSemiring [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where


instance instMulAction [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]

instance instDistribMulAction [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]

instance instModule [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) where
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul]

/-! ## Maps -/

/-! ## Additive sheaves -/

instance instAdditiveSheets [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)

theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}

theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩

theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

variable (m : ∀ p, A (f p) → X p)

theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Comonad_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

theorem Map.open_equal {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) :
    a.Open (fun p x => f p x = g p x) := by
  intro _ _ hs _ x h
  exact b.local_eq (hf hs) (hg hs) x h

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGASh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of CDGAs

A `CDGASh` consists of a CDGA at each stalk with sheets so that
algebraic operations are sheaf morphisms and degree predicates
define subsheaves (`Sheets.Open`). In particular there is the
degree-zero sheaf of rings, and a sheaf of modules in each degree.

We use maps across sites:

* `Map f A B`: a map from `A` to `B`, over a fixed geometric map `f`
  (which goes backwards).
* `Hom A B`: over identity.
* `Arrow A B`: bundles the geometric map. Useful to express naturality
  even when geometric maps are only propositionally equal.
* `Map.comp` for composition. Use `Map.pre`/`Map.post` for composing
  with a vertical (`Hom`) map, keeping prior geometric base.
* `Arrow.ext`, or `Map.arrow_ext_raw` using products of stalks.

Implementation: as with `CDGA` and `ModSh`, recommend
`@[implicit_reducible] def` rather than `abbrev` for constructors
of `CDGASh`, so for example the `Sheets.Additive` instance synthesizes.
For computations with composite `app`s it may help to set
`attribute [local implicit_reducible] Geom.comp Geom.id`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

structure CDGASh (S : Site.{u}) where
  stalk : S.pt → CDGA.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site} {V : Site}

attribute [instance] additive hasMul

section
variable (A : CDGASh S)

abbrev Raw := ∀ p, A.stalk p

/-- Sheets in a given degree. -/
@[implicit_reducible]
def pieceSheets (i : ℤ) : Sheets (fun p => (A.stalk p).Piece i) :=
  A.sheets.induceOpen (fun _ => GA.Piece.val) (fun _ => GA.Piece.val_injective)
    ((A.open_deg i).congr (fun _ _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by
      rintro ⟨x, rfl⟩; exact x.property⟩))

lemma map_piece_val (i : ℤ) : (A.pieceSheets i).Map A.sheets (fun _ => GA.Piece.val) :=
  fun _ _ h => h

instance pieceSheets_additive (i : ℤ) : (A.pieceSheets i).Additive where
  zero _ := A.sheets.good_zero _
  add _ _ _ h k := (A.map_piece_val i h).add (A.map_piece_val i k)
  neg _ _ h := (A.map_piece_val i h).neg

/-- Sheaf of rings in degree zero. -/
@[implicit_reducible]
def deg0 : RingSh S where
  stalk p := (A.stalk p).deg0
  sheets := A.pieceSheets 0
  good_zero := (A.pieceSheets 0).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := A.sheets.good_one _
  good_mul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

/-- Total ring as module over degree zero. -/
@[implicit_reducible]
def total : ModSh A.deg0 where
  stalk p := A.stalk p
  instModule p := (inferInstance : Module (A.stalk p).deg0 (A.stalk p))
  sheets := A.sheets
  good_zero := A.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul k

@[implicit_reducible]
def piece (i : ℤ) : ModSh A.deg0 where
  stalk p := (A.stalk p).Piece i
  instModule p := (inferInstance : Module (A.stalk p).deg0 ((A.stalk p).Piece i))
  sheets := A.pieceSheets i
  good_zero := (A.pieceSheets i).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

end

/-! ## Maps and arrows -/

/-- Map across a fixed geometric base. -/
structure Map (f : Geom T S) (A : CDGASh S) (B : CDGASh T) where
  app (p : T.pt) : (A.stalk (f p)).Hom (B.stalk p)
  map : (f.pullSheets A.sheets).Map B.sheets (fun p => (app p).f)

/-- Vertical map. -/
abbrev Hom (A : CDGASh S) (B : CDGASh S) := Map (.id S) A B

/-- Arrow (geometric base bundled). -/
structure Arrow (A : CDGASh S) (B : CDGASh T) where
  base : Geom T S
  toMap : Map base A B

variable {f f' : Geom T S} {g : Geom U T}
variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U} {D : CDGASh V}
variable {A' : CDGASh S} {B' : CDGASh T}

namespace Map

@[ext]
lemma ext {u v : Map f A B} (h : ∀ p, u.app p = v.app p) : u = v := by
  cases u; cases v; cases funext h; rfl

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B := ⟨_, u⟩

def id (A : CDGASh S) : A.Hom A where
  app _ := .id _
  map := by rw [Geom.pull_id]; exact .id _

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C where
  app p := (v.app p).comp (u.app (g p))
  map := u.map.pull_trans v.map

/-- Point map with prescribed first point. -/
def app' (u : Map f A B) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.app p

@[simp] lemma app'_rfl (u : Map f A B) (p) : u.app' p _ rfl = u.app p := rfl

end Map

namespace Arrow

@[implicit_reducible]
def id (A : CDGASh S) : A.Arrow A := (Map.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

end Arrow

namespace Map

@[simp] lemma id_arrow (A : CDGASh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

end Map

namespace Map

variable (u : Map f A B)

def rawMap : A.Raw →+* B.Raw where
  toFun x p := (u.app p).f (x (f p))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

@[simp] lemma id_rawMap (A : CDGASh S) : (id A).rawMap = .id _ := rfl

@[simp] lemma comp_rawMap_apply (v : Map g B C) (x : A.Raw) :
    (v.comp u).rawMap x = v.rawMap (u.rawMap x) := rfl

lemma map_piece (i : ℤ) :
    (f.pullSheets (A.pieceSheets i)).Map (B.pieceSheets i)
      (fun p => (u.app p).component i) :=
  fun _ _ h => u.map (f.pull_map (A.map_piece_val i) h)

@[implicit_reducible]
def deg0 : RingSh.Map f A.deg0 B.deg0 where
  stalk p := (u.app p).f0
  good := u.map_piece 0

@[simp] lemma deg0_rawMap_val (x : A.deg0.Raw) (p) :
    (u.deg0.rawMap x p).val = u.rawMap (fun q => (x q).val) p := rfl

end Map

/-! ## Pullback and constant sheaf -/

end CDGASh

namespace CDGASh

/-! ## Rings in degree zero -/

variable {S : Site} {T : Site} {U : Site}

@[implicit_reducible]
def only (R : RingSh S) : CDGASh S where
  stalk p := .only (R p)
  sheets := R.sheets
  additive := (inferInstance : R.sheets.Additive)
  hasMul := (inferInstance : R.sheets.HasMul)
  open_deg i := by
    change R.sheets.Open _
    by_cases e : i = 0
    · exact (Sheets.open_true R.sheets).congr (fun p x =>
        iff_of_true trivial ((GA.mem_only_deg _ x i).mpr (.inl e)))
    · have h : R.sheets.Map R.sheets (fun _ _ => 0) :=
        fun _ _ _ => R.good_zero
      exact ((Sheets.Map.id _).open_equal h).congr (fun p x =>
        ((GA.mem_only_deg _ x i).trans (or_iff_right e)).symm)
  map_sign := .id R.sheets
  map_d := fun _ _ _ => R.good_zero

/-! ## Constants -/

end CDGASh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGASh_Coalgebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction by coalgebras

For the Godement comonad G, if we equip stalk CDGAs with coactions
by CDGA morphisms, we get a sheaf of CDGAs. This is useful e.g. for
stalks defined by a universal property: the coaction can be
constructed by the same universal property. Also for constructing
maps of such sheaves: it suffices to commute with coactions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
namespace Site.G

variable {S : Site}

section
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {p : S.pt}

lemma Pred.congr {f g : ∀ q, A q → B q} {a : G A p} (ha : Pred P a)
    (h : ∀ q x, P q x → f q x = g q x) : G.map f a = G.map g a :=
  (pred_eq_iff f g a).mp (ha.mono h)

lemma Pred.congr₂ {f g : ∀ q, A q → B q → C q} {a : G A p} {b : G B p}
    (ha : Pred P a) (hb : Pred Q b)
    (h : ∀ q x y, P q x → Q q y → f q x y = g q x y) : G.map₂ f a b = G.map₂ g a b := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ, map₂_germ]
  exact germ_congr (fun _ _ => h _ _ _ (hs ..) (ht ..))

lemma map₂_swap (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    map₂ f a b = map₂ (fun q y x => f q x y) b a := by
  induction a, b using inductionOn₂
  simp

def addSubgroup [∀ q, AddGroup (A q)] (H : ∀ q, AddSubgroup (A q)) (p : S.pt) :
    AddSubgroup (G A p) where
  carrier := {a | Pred (fun q x => x ∈ H q) a}
  zero_mem' := pred_global p (fun _ => zero_mem _)
  add_mem' hx hy := Pred.map₂ hx hy (fun _ _ _ => add_mem)
  neg_mem' hx := Pred.map hx (fun _ _ => neg_mem)

lemma mem_addSubgroup [∀ q, AddGroup (A q)] (H : ∀ q, AddSubgroup (A q)) (a : G A p) :
    a ∈ addSubgroup H p ↔ Pred (fun q x => x ∈ H q) a := Iff.rfl

end

section
variable (A : S.pt → GA)

@[implicit_reducible]
def ga (p : S.pt) : GA where
  carrier := G (fun q => A q) p
  deg i := addSubgroup (fun q => (A q).deg i) p
  sign := mapRingHom (fun q => (A q).sign)
  sign_sign x := by simp [mapRingHom_apply, map_map]
  one_mem := pred_global p (fun q => (A q).one_mem)
  mul_mem hx hy := Pred.map₂ hx hy (fun q _ _ => (A q).mul_mem)
  sign_even {i x} hi hx :=
    (Pred.congr hx (fun q _ => (A q).sign_even hi)).trans (map_id x)
  sign_odd hi hx := Pred.congr hx (fun q _ => (A q).sign_odd hi)
  comm_even {i x} hi hx y := by
    change map₂ _ x y = map₂ _ y x
    rw [map₂_swap _ y]
    exact Pred.congr₂ hx (pred_true y) (fun q _ _ h _ => (A q).comm_even hi h _)
  comm_odd {i x} hi hx y := by
    change map₂ _ x y = map₂ _ (map _ y) x
    rw [map₂_map_left, map₂_swap _ y]
    exact Pred.congr₂ hx (pred_true y) (fun q _ _ h _ => (A q).comm_odd hi h _)
  mul_self_odd {i x} hi hx := by
    rw [mem_addSubgroup] at hx
    induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
    rw [← germ_zero y, ← germ_mul]
    exact germ_congr (fun q _ => (A q).mul_self_odd hi (hs ..))

variable {p : S.pt}

lemma ga_sign (x : G (fun q => A q) p) :
    (ga A p).sign x = map (fun q => (A q).sign) x := rfl

def extractGA (p : S.pt) : (ga A p).Hom (A p) where
  f := extractRingHom
  map_mem := Pred.extract
  map_sign x := extract_map (fun q => (A q).sign) x

def dupGA (p : S.pt) : (ga A p).Hom (ga (ga A) p) where
  f := dupRingHom
  map_mem := Pred.dup
  map_sign x := dup_map (fun q => (A q).sign) x

variable {A}

def mapGA {B : S.pt → GA} (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (ga A p).Hom (ga B p) where
  f := mapRingHom (fun q => (u q).f)
  map_mem h := Pred.map h (fun q _ => (u q).map_mem)
  map_sign x := by
    rw [ga_sign, ga_sign]
    dsimp only [ga]
    simp [mapRingHom_apply, map_map]

end

section
variable (A : S.pt → CDGA)

@[implicit_reducible]
def cdga (p : S.pt) : CDGA where
  toGA := ga (fun q => A q) p
  d := mapAddHom (fun q => (A q).d)
  d_mem h := Pred.map h (fun q _ => (A q).d_mem)
  d_mul x y := by
    change G (fun q => A q) p at x y
    rw [ga_sign]
    induction x, y using inductionOn₂
    dsimp only [ga]
    simp [← germ_add, ← germ_mul, CDGA.d_mul]
  d_sign x := by
    rw [ga_sign, ga_sign]
    change G (fun q => A q) p at x
    induction x using inductionOn
    dsimp only [ga]
    simp [← germ_neg]
  d_d x := by
    change G (fun q => A q) p at x
    induction x using inductionOn
    dsimp only [ga]
    simp [germ_zero]

lemma cdga_d {p : S.pt} (x : G (fun q => A q) p) :
    (cdga A p).d x = map (fun q => (A q).d) x := rfl

def extractCDGA (p : S.pt) : (cdga A p).Hom (A p) where
  toGA := extractGA (fun q => A q) p
  map_d x := extract_map (fun q => (A q).d) x

def dupCDGA (p : S.pt) : (cdga A p).Hom (cdga (cdga A) p) where
  toGA := dupGA (fun q => A q) p
  map_d x := dup_map (fun q => (A q).d) x

variable {A} {B : S.pt → CDGA} {C : S.pt → CDGA} {T : Site} {D : T.pt → CDGA}

def mapCDGA (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (cdga A p).Hom (cdga B p) where
  toGA := mapGA (A := fun q => A q) (B := fun q => B q) (fun q => (u q).toGA) p
  map_d x := by
    change map (fun q => (u q).f) (map (fun q => (A q).d) x) =
      map (fun q => (B q).d) (map (fun q => (u q).f) x)
    simp [map_map]

/-- A coaction defined on the stalk CDGAs. -/
structure IsCDGACoaction (u : ∀ q, (A q).Hom (cdga A q)) : Prop where
  counit (p) : (extractCDGA A p).comp (u p) = .id _
  coassoc (p) : (dupCDGA A p).comp (u p) = (mapCDGA u p).comp (u p)

lemma isCDGACoaction_iff (u : ∀ q, (A q).Hom (cdga A q)) :
    IsCDGACoaction u ↔ IsCoaction (A := fun q => A q) (fun q => (u q).f) :=
  ⟨fun h => ⟨fun p => CDGA.Hom.congr_f (h.counit p),
    fun p => CDGA.Hom.congr_f (h.coassoc p)⟩,
   fun h => ⟨fun p => CDGA.Hom.ext (h.counit p), fun p => CDGA.Hom.ext (h.coassoc p)⟩⟩

lemma IsCDGACoaction.isCoaction {u : ∀ q, (A q).Hom (cdga A q)}
    (h : IsCDGACoaction u) : IsCoaction (A := fun q => A q) (fun q => (u q).f) :=
  (isCDGACoaction_iff _).mp h

end

end Site.G

open Site (G)

namespace CDGASh

variable {S : Site} {T : Site}

section
variable (A : CDGASh S)

def coact (p : S.pt) : (A.stalk p).Hom (G.cdga A.stalk p) where
  f := {
    __ := A.sheets.coactAddHom p
    map_one' := A.sheets.global_one.coact p
    map_mul' := A.hasMul.mul.coact p
  }
  map_mem := (A.open_deg _).coact
  map_sign := A.map_sign.coact p
  map_d := A.map_d.coact p

end

section

variable {A : S.pt → CDGA}

@[implicit_reducible]
def ofCoactEq (a : Sheets (fun q => A q)) (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : a.coact = fun q x => (u q).f x) : CDGASh S where
  stalk := A
  sheets := a
  additive := a.additive_of_coact_add (by
    rw [h]; exact fun q => map_add (u q).f)
  hasMul := {
    one := by
      rw [Sheets.global_iff_coact, h]
      exact fun q => map_one (u q).f
    mul := by
      rw [Sheets.map₂_iff_coact, h]
      exact fun q => map_mul (u q).f
  }
  open_deg _ := by
    rw [Sheets.open_iff_coact, h]
    exact fun q _ => (u q).map_mem
  map_sign := by
    rw [Sheets.map_iff_coact, h]
    exact fun q => (u q).map_sign
  map_d := by
    rw [Sheets.map_iff_coact, h]
    exact fun q => (u q).map_d

lemma ofCoactEq_coact (a : Sheets (fun q => A q))
    (u : ∀ q, (A q).Hom (G.cdga A q)) (h : _) (p) :
    (ofCoactEq a u h).coact p = u p :=
  CDGA.Hom.ext fun x => congrFun (congrFun h p) x

@[implicit_reducible]
def ofCoalgebra (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : G.IsCDGACoaction u) : CDGASh S :=
  ofCoactEq (.ofCoalgebra _ h.isCoaction) u (Sheets.coact_ofCoalgebra ..)

end

end CDGASh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Eps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining one exterior variable

For odd k, `A.Eps hk` is A[ε] with ε of degree k. Use
`Eps.pair A hk a b` for a + ε b (variable on the **left**) and
`Eps.re`, `Eps.im` for the projections.

This uses `TrivSqZeroExt` with the sign-twisted left module structure.
We give its graded universal property.

In particular for k = -1, sections of the projection A[ε] → A encode
candidate differentials d on A (degree +1, signs and Leibniz, not
necessarily square zero; cf. `GA.IsD`). This is useful for constructing d
on presented algebras; d² = 0 can then be checked on generators since
it's a derivation.
-/

section

namespace OAI.NumberTheory.Transcendence.GA

/-! First we construct the graded ring; `EpsRaw` and declarations
in its namespace are implementation details. -/

/-! ## Constructing differentials -/

section
open Eps
variable {A : GA}

/-- If θ is a section, this map satisfies the derivation rules. -/
lemma Hom.jetD_isD (θ : Hom A A.jet) (h : ∀ x, re (θ.f x) = x) :
    A.IsD θ.jetD where
  d_mem {i x} hx := by simpa [jetD_apply] using ((mem_deg _ i).mp (θ.map_mem hx)).2
  d_mul x y := by simp [jetD_apply, h, add_comm]
  d_sign x := by simp [jetD_apply]

end

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

end OAI.NumberTheory.Transcendence.GA
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma eq_of_eval (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)

end pt

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Scheme.Hom

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_PrelogSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf pre-log structures

All on concrete sites. `P : PrelogSh A` has `P.stalk p : Prelog (A p)`,
with sheets on the monoids `P.M`. `P.IsLog` is the usual log condition
(checked on stalks; we also prove on sections). Over any ringed geometry
`a : RingSh.Map f A B`, a morphism is `φ : P.Map Q a`; `φ.stalk p`
is the pre-log ring morphism and `φ.map p` the monoid morphism.
`φ.rawMap` works like `RingSh.Map.rawMap`, allowing commutative square statements
without base equality transports.

Use `def`, not abbrev, when defining a `PrelogSh` (compare `RingSh` advice).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v w

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

namespace PLRingSh

variable (P : PLRingSh X)

namespace Map

variable {P}
variable {Q : PLRingSh Y} {R : PLRingSh Z}

abbrev stalk (φ : P.Map Q f) (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) :=
  (φ.log.stalk p).bundle

end Map

end PLRingSh

variable {A : RingSh X} {B : RingSh Y} {P : PrelogSh A} {Q : PrelogSh B}

abbrev PrelogSh.Map.bundle {a : RingSh.Map f A B} (φ : P.Map Q a) :
    P.bundle.Map Q.bundle f := ⟨a, φ⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_AssocSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

lemma toAssoc_strict (P : PrelogSh A) : P.toAssoc.IsStrict :=
  fun p => (P.stalk p).toAssoc_strict

lemma pushMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pushMap a).IsStrict :=
  fun p => (P.stalk (f p)).pushHom_strict (a p)

lemma pullMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pullMap a).IsStrict :=
  fun p => ((P.push a).toAssoc_strict p).comp (P.pushMap_strict a p)

end PrelogSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

variable {X}

lemma RegAt.smul {M : ModSh X.𝒪} {x : X} {s : X.Raw} {t : M.Raw}
    (h : X.RegAt x s) (ht : M.RegAt x t) :
    M.RegAt x (s • t) := h.to𝒪.smul ht

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_LogSch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace LogSch

variable {S T U : LogSch}

abbrev Hom.pl (f : S ⟶ T) : T.PL.Map S.PL f.geom := f.log.bundle

variable {X Y Z : Scheme.{0}}

section Divisorial

variable (X)

variable {X} {U : Set X} {V : Set Y} {W : Set Z}

/-- A scheme map sending `U` into the trivial locus lifts (uniquely) to a
morphism from the divisorial log structure. -/
def fromDivisorial (T : LogSch) (f : X ⟶ T.X)
    (h : ∀ x ∈ U, T.TrivialAt (f x)) : divisorial X U ⟶ T where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x m => ⟨f.mapOs x (T.α (f x) m), by
      obtain ⟨s, hs, rfl⟩ := T.log.exists_regAt m
      refine ⟨f.rawMap (T.log.raw s),
        (T.X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)).map f x, rfl, ?_⟩
      exact Eventually.of_forall fun y hy => (h y hy (s (f y))).map (f.mapOs y)⟩)
    (fun _ _ => rfl) (divisorial_injective X U)

@[simp] lemma fromDivisorial_hom (T : LogSch) (f : X ⟶ T.X) (h : ∀ x ∈ U, T.TrivialAt (f x)) :
    (T.fromDivisorial f h).hom = f := rfl

def divisorialMap (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    divisorial X U ⟶ divisorial Y V :=
  fromDivisorial _ f (fun _ hx => trivialAt_divisorial Y (h hx))

@[simp] lemma divisorialMap_hom (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    (divisorialMap f h).hom = f := rfl

end Divisorial

end LogSch

/-- A log scheme over a fixed log base.

Lightweight version of `Over`, with cross-base morphisms `Map` over
a specified base morphism. The actual Hom type is the special case
`Map ... (𝟙 _)`. -/
structure LogFam (S : LogSch) where
  total : LogSch
  π : total ⟶ S

namespace LogFam

variable {S T U : LogSch}

abbrev X (A : LogFam S) := A.total.X

@[ext]
structure Map (A : LogFam S) (B : LogFam T) (u : S ⟶ T) where
  hom : A.total ⟶ B.total
  w : hom ≫ B.π = A.π ≫ u

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

attribute [reassoc] Map.w

def Map.comp (g : B.Map C v) (f : A.Map B u) : A.Map C (u ≫ v) :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w_assoc]⟩

@[simp] lemma Map.comp_hom (g : B.Map C v) (f : A.Map B u) :
    (g.comp f).hom = f.hom ≫ g.hom := rfl

def Map.castBase (f : A.Map B u) {u' : S ⟶ T} (e : u = u') : A.Map B u' :=
  ⟨f.hom, e ▸ f.w⟩

@[simp] lemma Map.castBase_hom (f : A.Map B u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).hom = f.hom := rfl

instance instLargeCategory : LargeCategory (LogFam S) where
  Hom A B := A.Map B (𝟙 _)
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := (g.comp f).castBase (Category.id_comp _)
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

@[ext] lemma hom_ext {f g : A ⟶ A'} (e : f.hom = g.hom) : f = g := Map.ext e

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl
@[simp] lemma comp_hom {A'' : LogFam S} (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homMk (f : A.total ⟶ A'.total) (h : f ≫ A'.π = A.π) : A ⟶ A' :=
  ⟨f, h.trans (Category.comp_id _).symm⟩

@[simp] lemma homMk_hom (f : A.total ⟶ A'.total) (h) :
    (homMk f h).hom = f := rfl

@[reassoc (attr := simp)] lemma Map.over (f : A ⟶ A') :
    f.hom ≫ A'.π = A.π := f.w.trans (Category.comp_id _)

def Map.pre (f : A.Map B u) (g : A' ⟶ A) : A'.Map B u :=
  (f.comp g).castBase (Category.id_comp _)

def Map.post (f : A.Map B u) (g : B ⟶ B') : A.Map B' u :=
  (Map.comp g f).castBase (Category.comp_id _)

@[simp] lemma Map.pre_hom (f : A.Map B u) (g : A' ⟶ A) :
    (f.pre g).hom = g.hom ≫ f.hom := rfl

@[simp] lemma Map.post_hom (f : A.Map B u) (g : B ⟶ B') :
    (f.post g).hom = f.hom ≫ g.hom := rfl

@[implicit_reducible]
def forget (S : LogSch) : LogFam S ⥤ LogSch where
  obj := total
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def toOver (S : LogSch) : LogFam S ⥤ Over S where
  obj A := Over.mk A.π
  map f := Over.homMk f.hom f.over
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def fromOver (S : LogSch) : Over S ⥤ LogFam S where
  obj A := ⟨A.left, A.hom⟩
  map f := homMk f.left (Over.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def post (u : S ⟶ T) : LogFam S ⥤ LogFam T where
  obj A := ⟨A.total, A.π ≫ u⟩
  map f := homMk f.hom (Map.over_assoc f u)
  map_id _ := rfl
  map_comp _ _ := rfl

def postMap (A : LogFam S) (u : S ⟶ T) : A.Map ((post u).obj A) u :=
  ⟨𝟙 _, Category.id_comp _⟩

@[simp] lemma postMap_hom (A : LogFam S) (u : S ⟶ T) :
    (A.postMap u).hom = 𝟙 A.total := rfl

@[implicit_reducible]
def self (S : LogSch) : LogFam S := ⟨S, 𝟙 S⟩

section Pull

variable (B : LogFam T) (hu : u.IsStrict) {Y : Scheme.{0}} (i : Y ⟶ B.X) (j : Y ⟶ S.X)
variable (w : i ≫ B.π.hom = j ≫ u.hom)

/-- Form the strict pullback family over a given scheme square. -/
@[implicit_reducible]
def pull : LogFam S where
  total := B.total.pull i
  π := hu.lift (B.total.pullMap i ≫ B.π) j w.symm

@[simp] lemma pull_π_hom : (B.pull hu i j w).π.hom = j := rfl

def pullMap : (B.pull hu i j w).Map B u :=
  ⟨B.total.pullMap i, (hu.lift_comp (B.total.pullMap i ≫ B.π) j w.symm).symm⟩

@[simp] lemma pullMap_hom : (B.pullMap hu i j w).hom = B.total.pullMap i := rfl

end Pull

section BaseChange

-- Clients import pullbacks of schemes.
open Limits

variable [HasPullbacks Scheme.{0}]

/-- Base change along a strict morphism. -/
@[implicit_reducible]
def baseChange (B : LogFam T) (hu : u.IsStrict) : LogFam S :=
  B.pull hu (pullback.fst _ _) (pullback.snd _ _) pullback.condition

end BaseChange

section Diagram

variable {J I : Type*} [Category* J] [Category* I]

/-- Natural family morphism over a map of bases. -/
@[ext]
structure DMap (F : J ⥤ LogFam S) (G : J ⥤ LogFam T) (u : S ⟶ T) where
  app (i : J) : (F.obj i).Map (G.obj i) u
  naturality {i j : J} (a : i ⟶ j) :
    (F.map a).hom ≫ (app j).hom = (app i).hom ≫ (G.map a).hom

attribute [reassoc] DMap.naturality

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

open IdealSheafData

namespace IdealSheafData

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

@[simp] lemma comap_prod {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comap_top]
  | @insert i s h ih => simp only [Finset.prod_insert h, comap_mul, ih]

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Point
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating ideal sheaves at points -/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

open Scheme IdealSheafData

namespace Scheme.IdealSheafData

variable (I J : X.IdealSheafData)

lemma eval_map (a : X.pt A) (φ : A →+* B) :
    I.eval (a.map φ) = (I.eval a).map φ := by
  apply Sp.ideal_injective
  rw [ideal_eval, ← Sp.comap_ideal, ideal_eval, pt.hom_map, comap_comp]

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Chart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app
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

/-- A (not necessarily strict) chart: a map on pre-log structures
from a constant base. -/
@[ext]
structure Chart (B : PLRing) (P : PLRingSh X) where
  stalk (p : X.pt) : B.Hom (P.stalk p)
  global_ring (a : B.A) : P.A.sheets.Global (fun p => (stalk p).ring a)
  global_map (m : B.M) : P.log.sheets.Global (fun p => (stalk p).map m)

namespace Chart

variable {A : PLRing} {B : PLRing} {C : PLRing}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

def IsStrict (c : Chart B P) : Prop := ∀ p, (c.stalk p).log.IsStrict

def pre (c : Chart B P) (u : A.Hom B) : Chart A P where
  stalk p := (c.stalk p).comp u
  global_ring a := c.global_ring (u.ring a)
  global_map m := c.global_map (u.map m)

def post (c : Chart B P) (φ : P.Map Q f) : Chart B Q where
  stalk p := (φ.stalk p).comp (c.stalk (f p))
  global_ring a := φ.ring.good.global (f.pull_global (c.global_ring a))
  global_map m := φ.log.good.global (f.pull_global (c.global_map m))

variable (c : Chart B P)

@[simp] lemma pre_stalk (u : A.Hom B) (p : X.pt) :
    (c.pre u).stalk p = (c.stalk p).comp u := rfl

@[simp] lemma post_stalk (φ : P.Map Q f) (p : Y.pt) :
    (c.post φ).stalk p = (φ.stalk p).comp (c.stalk (f p)) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

def ring : B.A →+* P.A.Raw where
  toFun a p := (c.stalk p).ring a
  map_one' := funext fun p => map_one (c.stalk p).ring
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).ring _ _
  map_zero' := funext fun p => map_zero (c.stalk p).ring
  map_add' _ _ := funext fun p => map_add (c.stalk p).ring _ _

def map : B.M →* P.log.Raw where
  toFun m p := (c.stalk p).map m
  map_one' := funext fun p => map_one (c.stalk p).map
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).map _ _

@[simp] lemma comm (m : B.M) : P.log.raw (c.map m) = c.ring (B.α m) :=
  funext fun p => (c.stalk p).comm m

@[simp] lemma pre_ring (u : A.Hom B) (a : A.A) :
    (c.pre u).ring a = c.ring (u.ring a) := rfl

@[simp] lemma pre_map (u : A.Hom B) (m : A.M) :
    (c.pre u).map m = c.map (u.map m) := rfl

@[simp] lemma post_ring (φ : P.Map Q f) (a : B.A) :
    (c.post φ).ring a = φ.ring.rawMap (c.ring a) := rfl

@[simp] lemma post_map (φ : P.Map Q f) (m : B.M) :
    (c.post φ).map m = φ.log.rawMap (c.map m) := rfl

lemma ext_raw {c d : Chart B P} (h : ∀ a, c.ring a = d.ring a)
    (h' : ∀ m, c.map m = d.map m) : c = d :=
  Chart.ext (funext fun p => PLRing.Hom.ext (RingHom.ext fun a => congrFun (h a) p)
    (MonoidHom.ext fun m => congrFun (h' m) p))

/-- A chart as a morphism from the constant sheaf, over any geometry. -/
def toMapOver (g : Geom X Y) : (_root_.OAI.NumberTheory.Transcendence.PLRingSh.const Y B).Map P g where
  ring := {
    stalk p := (c.stalk p).ring
    good := by
      change (g.pullSheets (Sheets.const Y B.A)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_ring }
  log := {
    stalk p := (c.stalk p).log
    good := by
      change (g.pullSheets (Sheets.const Y B.M)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_map }

abbrev toMap := c.toMapOver (.id X)

def const (X : Site) (B : PLRing) : Chart B (PLRingSh.const X B) where
  stalk _ := .id _
  global_ring a := Sheets.global_const X a
  global_map m := Sheets.global_const X m

section

variable {c : Chart B P} (hc : c.IsStrict)
variable {a : RingSh.Map f P.A Q.A}


include hc in
lemma IsStrict.map_ext (hq : Q.log.IsLog) {φ ψ : P.log.Map Q.log a}
    (he : ∀ m, φ.rawMap (c.map m) = ψ.rawMap (c.map m)) : φ = ψ :=
  PrelogSh.Map.ext (funext fun p => (hc (f p)).ext (hq p) (fun m => congrFun (he m) p))

def IsStrict.lift (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x) :
    P.log.Map Q.log a := by
  refine PrelogSh.Map.IsStrict.descOf (φ := c.toMap.log) hc hq a
    (d.toMapOver f).log (Geom.id_comp f).symm ?_
  intro s
  exact funext fun p => congrFun (e (s (f p))) p

@[simp] lemma IsStrict.lift_rawMap (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x)
    (m : B.M) :
    (hc.lift hq d a e).rawMap (c.map m) = d.map m := by
  change (hc.lift hq d a e).rawMap (c.toMap.log.rawMap (fun _ => m)) = _
  erw [IsStrict.lift, PrelogSh.Map.IsStrict.descOf_rawMap]
  rfl

end

end Chart

end PLRingSh

namespace LogSch

abbrev Chart (B : PLRing) (S : LogSch) := PLRingSh.Chart B S.PL

end LogSch

variable {S T U : LogSch}

namespace PLRingSh.Chart

section
variable {A : PLRing} {B : PLRing}

def pull (c : LogSch.Chart B T) (f : S ⟶ T) : LogSch.Chart B S :=
  c.post f.pl

@[simp] lemma pull_ring (c : LogSch.Chart B T) (f : S ⟶ T) (a : B.A) :
    (c.pull f).ring a = f.hom.rawMap (c.ring a) := rfl

@[simp] lemma pull_map (c : LogSch.Chart B T) (f : S ⟶ T) (m : B.M) :
    (c.pull f).map m = f.rawMap (c.map m) := rfl

@[simp] lemma pull_id (c : LogSch.Chart B S) : c.pull (𝟙 S) = c :=
  ext_raw (by simp) (fun _ => rfl)

lemma IsStrict.log_ext {c : LogSch.Chart B T} (hc : c.IsStrict)
    {f g : S ⟶ T} (h : f.hom = g.hom) (h' : c.pull f = c.pull g) : f = g := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, ψ⟩
  cases h
  have e : φ = ψ := hc.map_ext S.isLog (fun m => congrArg (fun d => d.map m) h')
  cases e
  rfl


end

universe u v
variable {A : PLRing.{0,u}} {B : PLRing.{0,v}}

/-- Underlying geometric morphism of a chart. -/
def geom (c : LogSch.Chart B S) : S.X ⟶ Sp B.A :=
  Scheme.Hom.ofSpCoord c.ring (fun a =>
    S.X.regOn_𝒪.mp ((c.global_ring a).regOn Set.univ))

@[simp] lemma spCoord_geom (c : LogSch.Chart B S) :
    c.geom.spCoord = c.ring :=
  Scheme.Hom.spCoord_ofSpCoord ..

@[simp] lemma geom_pull (c : LogSch.Chart B T) (f : S ⟶ T) :
    (c.pull f).geom = f.hom ≫ c.geom :=
  Scheme.Hom.ext_spCoord _ _ (by
    intro
    rw [spCoord_geom, pull_ring, Scheme.Hom.comp_spCoord, spCoord_geom])

@[simp] lemma geom_pre (c : LogSch.Chart B S) (u : A.Hom B) :
    (c.pre u).geom = c.geom ≫ Sp.map u.ring :=
  Scheme.Hom.ext_spCoord _ _ (by
    intro
    rw [spCoord_geom, pre_ring, Scheme.Hom.spCoord_comp_map, spCoord_geom])

variable {c : LogSch.Chart B T}

lemma ring_of_geom (d : LogSch.Chart B S) (f : S.X ⟶ T.X)
    (e : f ≫ c.geom = d.geom) (a : B.A) : f.rawMap (c.ring a) = d.ring a := by
  rw [← spCoord_geom, ← Scheme.Hom.comp_spCoord, e, spCoord_geom]

def IsStrict.liftLog (hc : c.IsStrict) (d : LogSch.Chart B S) (f : S.X ⟶ T.X)
    (e : f ≫ c.geom = d.geom) : S ⟶ T :=
  ⟨f, hc.lift S.isLog d f.map𝒪 (ring_of_geom d f e)⟩

@[simp] lemma IsStrict.liftLog_hom (hc : c.IsStrict) (d : LogSch.Chart B S)
    (f : S.X ⟶ T.X) (e) : (hc.liftLog d f e).hom = f := rfl

@[simp] lemma IsStrict.pull_liftLog (hc : c.IsStrict) (d : LogSch.Chart B S)
    (f : S.X ⟶ T.X) (e) : c.pull (hc.liftLog d f e) = d :=
  ext_raw (ring_of_geom d f e) (hc.lift_rawMap S.isLog d f.map𝒪 (ring_of_geom d f e))

/-- An affine chart: the scheme itself presents the affine log scheme of B. -/
structure IsAffine (c : LogSch.Chart B T) : Prop where
  strict : c.IsStrict
  iso : IsIso c.geom

namespace IsAffine

variable (hc : c.IsAffine)

include hc in
lemma hom_ext {f g : S ⟶ T} (h : c.pull f = c.pull g) : f = g := by
  have := hc.iso
  exact hc.strict.log_ext ((cancel_mono c.geom).mp (by rw [← geom_pull, h, geom_pull])) h

def lift (d : LogSch.Chart B S) : S ⟶ T :=
  letI := hc.iso
  hc.strict.liftLog d (d.geom ≫ inv c.geom) (by simp)

@[simp] lemma pull_lift (d : LogSch.Chart B S) : c.pull (hc.lift d) = d := by
  unfold lift; exact hc.strict.pull_liftLog ..

@[simp] lemma lift_pull (f : S ⟶ T) : hc.lift (c.pull f) = f :=
  hc.hom_ext (pull_lift ..)

end IsAffine

end PLRingSh.Chart

namespace LogSch

variable (K : Type) [CommRing K]

/-- Structure map from constant ring on Spec. -/
def spRing : RingSh.Map (.id _) (.const _ K) (Sp K).𝒪 where
  stalk p := (Pi.evalRingHom (Sp K).Os p).comp Sp.raw
  good := by
    rw [Geom.pull_id]
    refine Sheets.map_from_const fun a U =>
      Sheets.RegOn.good (s := Sp.raw a) ?_
    exact fun x _ => (Sp.regAt_raw a x).to𝒪

variable (B : PLRing.{0,0})

/-- Affine log scheme attached to a pre-log ring. -/
@[implicit_reducible]
def affine : LogSch where
  X := Sp B.A
  log := (PrelogSh.const _ B.log).pull (spRing B.A)
  isLog := PrelogSh.pull_isLog _ _

@[implicit_reducible]
def affineChart : Chart B (affine B) :=
  (PLRingSh.Chart.const _ B).post
    ⟨spRing B.A, PrelogSh.pullMap (PrelogSh.const _ B.log) _⟩

@[simp] lemma affineChart_geom : (affineChart B).geom = 𝟙 (Sp B.A) := by
  refine Scheme.Hom.ext_spCoord _ _ ?_
  intro a
  rw [PLRingSh.Chart.spCoord_geom, Scheme.Hom.spCoord_def]
  exact (DFunLike.congr_fun (Scheme.Hom.id_rawMap (Sp B.A)) (Sp.raw a)).symm

lemma affineChart_isAffine : (affineChart B).IsAffine where
  strict := PrelogSh.pullMap_strict (PrelogSh.const _ B.log) (spRing B.A)
  iso := (affineChart_geom B).symm ▸ (inferInstance : IsIso (𝟙 (Sp B.A)))

def affineHom {B : PLRing.{0,0}} (c : Chart B S) : S ⟶ affine B :=
  (affineChart_isAffine B).strict.liftLog c c.geom
    (by rw [affineChart_geom]; exact Category.comp_id c.geom)

@[simp] lemma affineHom_hom {B : PLRing.{0,0}} (c : Chart B S) :
    (affineHom c).hom = c.geom := rfl

@[simp] lemma pull_affineHom (c : Chart B S) :
    (affineChart B).pull (affineHom c) = c :=
  (affineChart_isAffine B).strict.pull_liftLog ..

variable {B} {A C : PLRing.{0,0}}

/-- Morphism of affine log schemes induced by a map of pre-log rings. -/
def affineMap (φ : A.Hom B) : affine B ⟶ affine A :=
  (affineChart_isAffine A).strict.liftLog ((affineChart B).pre φ)
    (Sp.map φ.ring) (by
      rw [affineChart_geom, PLRingSh.Chart.geom_pre, affineChart_geom]
      exact (Category.comp_id (Sp.map φ.ring)).trans (Category.id_comp _).symm)

@[simp] lemma affineMap_hom (φ : A.Hom B) : (affineMap φ).hom = Sp.map φ.ring := rfl

@[simp] lemma pull_affineMap (φ : A.Hom B) :
    (affineChart A).pull (affineMap φ) = (affineChart B).pre φ :=
  (affineChart_isAffine A).strict.pull_liftLog ..

@[simp] lemma affineMap_id (A : PLRing.{0,0}) : affineMap (.id A) = 𝟙 _ :=
  (affineChart_isAffine A).hom_ext (by simp)

/-- Standard units-base chart given a morphism to Spec. -/
@[implicit_reducible]
def fromSp {K : Type} [CommRing K] (S : LogSch) (f : S.X ⟶ Sp K) :
    Chart (Prelog.units K).bundle S where
  stalk p := (Prelog.unitsHom (S.isLog p)
    ((Pi.evalRingHom S.X.Os p).comp f.spCoord)).bundle
  global_ring a U := Sheets.RegOn.good (s := f.spCoord a)
    (fun x _ => (f.regAt_spCoord a x).to𝒪)
  global_map m U := by
    let u (p) : (S.X.Os p)ˣ := Units.map ((Pi.evalRingHom S.X.Os p).comp f.spCoord) m
    exact S.isLog.good_unit (s := fun p _ => u p)
      (Sheets.RegOn.good (s := f.spCoord (Units.val m))
        (fun x _ => (f.regAt_spCoord (Units.val m) x).to𝒪))

@[simp] lemma fromSp_ring (f : S.X ⟶ Sp K) :
    (S.fromSp f).ring = f.spCoord := rfl

@[simp] lemma fromSp_geom (f : S.X ⟶ Sp K) : (S.fromSp f).geom = f :=
  Scheme.Hom.ext_spCoord _ _ (fun a => by rw [PLRingSh.Chart.spCoord_geom, fromSp_ring])

@[implicit_reducible]
def unitsChart : Chart (Prelog.units K).bundle (units (Sp K)) :=
  (units (Sp K)).fromSp (𝟙 _)

@[simp] lemma unitsChart_geom : (unitsChart K).geom = 𝟙 (Sp K) := fromSp_geom ..

end LogSch

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth ((i ⁻¹ᵁ U).ι ≫ f') := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)

end affine

lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _

lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩

lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale ((i ⁻¹ᵁ U).ι ≫ f') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Lift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma exists_affineSpace_on_of_chart [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Chart y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, etale_iff_forall_etaleAt.mpr (fun y ↦
    (chart_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors at points of a scheme

See `RingHom.Tangent` for the underlying derivations. Since we model
at a stalk, application to raw functions (`v.raw`) makes sense on the
nose. This is handy for functoriality and changing the point.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

variable (v w : f.Tangent x)

lemma raw_mul (s t : X.Raw) :
    v.raw (s * t) = x.eval s * v.raw t + x.eval t * v.raw s :=
  RingHom.Tangent.leibniz v (s _) (t _)

end Tangent

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

section
noncomputable section

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

variable (v : f.Tangent x)

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]


omit [IsLocalRing k] in
lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma bijective_prod_relD {a : X ⟶ Y} {b : X ⟶ T} {g : Y ⟶ S} {q : T ⟶ S}
    (sq : IsPullback a b g q)
    (ha : a ≫ g = f) (hb : b ≫ q = f) {z : T.pt k}
    (hw : a.pt x = w) (hz : b.pt x = z) :
    Function.Bijective ((a.relD ha hw).prod (b.relD hb hz)) := by
  subst w z
  constructor
  · intro u v e
    apply Tangent.dualPt_injective
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at e
    exact pb_ext sq
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.1)
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.2)
  · rintro ⟨u, v⟩
    obtain ⟨d, hd, h1, h2⟩ := pb_dual sq u.map_red_dualPt v.map_red_dualPt
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt, ← pt_comp, ← pt_comp, sq.w])
    have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
      rw [← ha, pt_comp, h1, Tangent.pt_dualPt, pt_comp]
    obtain ⟨t, rfl⟩ := Tangent.exists_dualPt d hd hf
    refine ⟨t, ?_⟩
    rw [LinearMap.prod_apply, Function.prod, Prod.mk.injEq]
    exact ⟨Tangent.dualPt_injective (by rw [relD_dualPt, h1]),
      Tangent.dualPt_injective (by rw [relD_dualPt, h2])⟩

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Rdim
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

section

open Module
open scoped TensorProduct KaehlerDifferential

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [IsLocalRing A] {f : R →+* A}

lemma FormallySmooth.basis_tangent (h : f.FormallySmooth) (he : f.EssFiniteType) (x : A →+* B) :
    Nonempty (Basis (Fin f.rdim) B (f.Tangent x)) := by
  algebraize [f, x]
  have : Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
  exact ⟨((finBasis A Ω[A⁄R]).baseChange B).dualBasis.map (Tangent.dualEquiv R A B)⟩

lemma FormallySmooth.finrank_tangent (h : f.FormallySmooth) (he : f.EssFiniteType)
    [Nontrivial B] (x : A →+* B) : finrank B (f.Tangent x) = f.rdim := by
  obtain ⟨b⟩ := h.basis_tangent he x
  rw [finrank_eq_card_basis b, Fintype.card_fin]

lemma FormalChart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → A}
    (h : f.FormalChart z) (he : f.EssFiniteType) :
    f.rdim = Nat.card ι := by
  rw [← h.formallySmooth.finrank_tangent he (RingHom.id A),
    (LinearEquiv.ofBijective _ (h.bijective_evalPi _)).finrank_eq]
  let := Fintype.ofFinite ι
  rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma Chart.rdim {ι : Type*} [_root_.Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    f.rdim x = Nat.card ι :=
  h.formal.rdim h.fpAt.essFiniteType

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Module.Free A (g.Tangent (f.pt a)) := Module.Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

namespace RingHom
open Module

section Local

variable [IsLocalRing A]

lemma UnramCoord.exists_chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) :
    ∃ a : Fin f.rdim → ι, f.FormalChart (z ∘ a) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R A := hf
  have : Algebra.EssFiniteType R A := ft
  obtain ⟨κ, a, b, hb⟩ := exists_basis_of_span_of_flat (D R A ∘ z) (unramCoord_iff.mp h)
  have hc : f.FormalChart (z ∘ a) := FormalChart.of_basis ‹_› b hb
  have := hc.formalCoord.finite ft
  rw [hc.rdim_eq]
  exact ⟨a ∘ (Finite.equivFin κ).symm, hc.reindex (Finite.equivFin κ).symm⟩

lemma FormallySmooth.exists_chart (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    ∃ z : Fin f.rdim → A, f.FormalChart z :=
  (unramCoord_id f).exists_chart h ft

lemma UnramCoord.chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) [_root_.Finite ι] (le : Nat.card ι ≤ f.rdim) :
    f.FormalChart z := by
  obtain ⟨a, ha⟩ := h.exists_chart hf ft
  have inj := ha.formalCoord.injective.of_comp
  have eq := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at eq
  let e := Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Nat.card_fin _).trans (le_antisymm eq le)⟩)
  convert (show f.FormalChart (z ∘ e) from ha).reindex e.symm using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp

lemma FormalCoord.exists_chart_of_unramCoord (h : f.FormalCoord z) (ft : f.EssFiniteType)
    {t : κ → A} (ht : f.UnramCoord (Sum.elim z t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ, f.FormalChart (Sum.elim z (t ∘ a)) := by
  let p := algebraMap R (MvPolynomial ι R)
  let g := MvPolynomial.eval₂Hom f z
  have ge : g.comp p = f := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have gz : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' _ _)
  have gt : g.UnramCoord t :=
    .of_comp (f := p) (z := MvPolynomial.X) (by rw [ge, gz]; exact ht)
  obtain ⟨a, ha⟩ := gt.exists_chart h (.of_comp p (by rwa [ge]))
  have hp : p.FormalChart MvPolynomial.X := formalChart_X _ _
  have hc := hp.comp ha
  rw [ge, gz] at hc
  have := h.finite ft
  rw [hc.rdim_eq, Nat.card_sum, Nat.card_fin, Nat.add_sub_cancel_left]
  exact ⟨a, hc⟩

lemma FormalCoord.exists_chart (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    ∃ t : Fin (f.rdim - Nat.card ι) → A, f.FormalChart (Sum.elim z t) :=
  h.exists_chart_of_unramCoord ft (t := _root_.id)
    ((unramCoord_id f).mono fun a _ => ⟨.inr a, rfl⟩)

open IsLocalRing

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Scheme
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

universe w u v

lemma AlgebraicGeometry.Scheme.Hom.Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.mapOs x) z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun x hx => mem_nilradical.mpr (hn x hx))
  ext _ hn := h.ext_mapOs_nil (fun x hx => mem_nilradical.mpr (hn x hx))

open Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_TraySh_PLDiagram
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

/-- Arrow (geometric base bundled). -/
structure Arrow (A : PLRingSh S) (B : PLRingSh T) where
  base : Geom T S
  toMap : Map A B base

variable {f f' : Geom T S} {g : Geom U T}
variable {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U} {D : PLRingSh V}
variable {A' : PLRingSh S} {B' : PLRingSh T}

abbrev Arrow.stalk (u : A.Arrow B) := u.toMap.stalk

namespace Map

lemma ext_stalk {u v : Map A B f} (h : ∀ p, u.stalk p = v.stalk p) : u = v := by
  apply ext
  apply PLRing.Hom.ext
  · refine RingHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.ring (x (f p))) (h p)
  · refine MonoidHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.map (x (f p))) (h p)

@[implicit_reducible]
def arrow (u : Map A B f) : A.Arrow B := ⟨_, u⟩

/-- Point map with prescribed first point. -/
def stalk' (u : Map A B f) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.stalk p

@[simp] lemma stalk'_rfl (u : Map A B f) (p) : u.stalk' p _ rfl = u.stalk p := rfl

end Map

namespace Arrow

lemma ext {u v : A.Arrow B} (e : u.base = v.base)
    (h : ∀ p, u.stalk p ≍ v.stalk p) : u = v := by
  cases u; cases v; cases e
  cases Map.ext_stalk (fun p => eq_of_heq (h p))
  rfl

@[implicit_reducible]
def id (A : PLRingSh S) : A.Arrow A := (Map.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (u.base.comp_id) fun _ => .rfl

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (u.base.id_comp) fun _ => .rfl

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (u.base.comp_assoc v.base w.base).symm fun _ => .rfl

end Arrow

namespace Map

@[simp] lemma id_arrow (A : PLRingSh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map B C g) (u : Map A B f) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

end Map


end PLRingSh

universe u v w
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure PLRingCoeffs (S : Sites.{u} J) where
  obj (i : J) : PLRingSh.{u, v, w} (S.obj i)
  move {i j : J} (f : i ⟶ j) : PLRingSh.Map (obj j) (obj i) (S.map f)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
@[ext] structure Map (f : T.Map S) (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : PLRingSh.Map (A.obj i) (B.obj i) (f.app i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow


/-- Total arrow. -/
@[ext] structure Arrow (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : PLRingCoeffs S} {A' : PLRingCoeffs S}
  {B : PLRingCoeffs T} {B' : PLRingCoeffs T}
  {C : PLRingCoeffs U} {D : PLRingCoeffs V}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

@[implicit_reducible]
def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg PLRingSh.Arrow.base (u.naturality g).symm

@[implicit_reducible]
def id (A : PLRingCoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by simp

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← PLRingSh.Arrow.comp_assoc, v.naturality, PLRingSh.Arrow.comp_assoc, u.naturality,
      ← PLRingSh.Arrow.comp_assoc]

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.comp_id _)

end Arrow

namespace Map

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B where
  app i := (u.app i).arrow
  naturality g := u.naturality g

@[simp] lemma arrow_app (u : Map f A B) (i) :
    u.arrow.app i = (u.app i).arrow := rfl

end Map

/-! ## Reindexing -/

@[implicit_reducible]
def reindex (A : PLRingCoeffs S) (F : I ⥤ J) : PLRingCoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

@[implicit_reducible]
def Arrow.reindex (u : A.Arrow B) (F : I ⥤ J) : (A.reindex F).Arrow (B.reindex F) where
  app i := u.app (F.obj i)
  naturality g := u.naturality (F.map g)


/-! ## Vertical maps -/


/-! ## Constant coefficients -/

end PLRingCoeffs

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_TraySh_PLDiagramGeom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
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

/-! ## Compatible charts -/

variable {B : PLRing} {A : PLRing} {C : PLRing}

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

@[ext] structure Chart (B : PLRing) (P : PLRingCoeffs S) where
  app (i : J) : PLRingSh.Chart B (P.obj i)
  naturality {i j} (g : i ⟶ j) : (app j).post (P.move g) = app i

end PLRingCoeffs

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K ⊔ L,Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

end FGAt

open scoped nonZeroDivisors

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

lemma isPullback (h : I.IsBlowup p) {g : Z ⟶ X} [Flat g] {i : W ⟶ Y} {q : W ⟶ Z}
    (h' : (I.comap g).IsBlowup q) (e : i ≫ p = q ≫ g) :
    IsPullback i q p g :=
  isPullback_of_snd (h.baseChangeFlat (IsPullback.of_hasPullback p g)) h' e

lemma restrict (h : I.IsBlowup p) (U : X.Opens) :
    (I.comap U.ι).IsBlowup (p ∣_ U) :=
  h.baseChangeFlat (isPullback_morphismRestrict p U).flip

lemma isIso_restrict (h : I.IsBlowup p) (U : X.Opens)
    (hu : ∀ x ∈ U, x ∉ I.support) : IsIso (p ∣_ U) := by
  have he : I.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
    exact fun x hx ↦ False.elim (hu x.1 x.2 hx)
  apply (h.restrict U).isIso_of_isCartier
  rw [he]
  exact isCartier_top

end IsBlowup

namespace Blowup

variable (I)

variable {I}

/-- Terminal chart over an open by blowing up that open. -/
lemma final_overOpen (i : Z ⟶ X) [IsOpenImmersion i] {q : W ⟶ Z}
    (h : (I.comap i).IsBlowup q) : Final (overOpen I i) (q ≫ i) where
  good := show (I.comap (q ≫ i)).IsCartier from by rw [comap_comp]; exact h.isCartier
  holds w := ⟨q w,rfl⟩
  lift f hf hc := by
    let g := IsOpenImmersion.lift i f (Set.range_subset_iff.mpr hc)
    have hg : g ≫ i = f := IsOpenImmersion.lift_fac ..
    have he : ((I.comap i).comap g).IsCartier := by rw [← comap_comp, hg]; exact hf
    refine ⟨h.lift g he, (h.lift_fac_assoc _ _ _).trans hg, fun a ha ↦
      h.unique he ?_ (h.lift_fac ..)⟩
    rw [← cancel_mono i, Category.assoc, hg]
    exact ha

lemma hasFinal_of_openCover (𝒰 : OpenCover.{u} X)
    (h : ∀ i, HasFinal (P := (I.comap (𝒰.f i)).blowupProblem) ⊤) :
    HasFinal (P := I.blowupProblem) ⊤ := by
  refine hasFinal _ (covers_openCover I 𝒰) fun i ↦ ?_
  obtain ⟨Y,p,hp⟩ := h i
  exact ⟨Y,_,final_overOpen _ ((isBlowup_iff _ _).mpr hp)⟩

end Blowup

open Blowup

variable {K : X.IdealSheafData}

lemma exists_le_stalk_comap (f : Y ⟶ X) (hf : (I.comap f).IsCartier)
    {ι : Sort*} (J : ι → X.IdealSheafData) (h : (⨆ i, J i) = I) (y : Y) :
    ∃ i, (I.comap f).stalk y ≤ ((J i).comap f).stalk y := by
  apply (hf.principal y).le_of_iSup (fun i ↦ ((J i).comap f).stalk y)
  have e : (⨆ i, (J i).comap f) = I.comap f := by
    rw [← h]; exact (map_gc f).l_iSup.symm
  exact (stalk_iSup y (fun i ↦ (J i).comap f)).symm.trans (congrArg (stalk · y) e)

lemma covers_chartCondition {ι : Type u} (J : ι → X.IdealSheafData)
    (h : iSup J = I) :
    Covers (fun i ↦ chartCondition ((le_iSup J i).trans h.le)) :=
  fun _ f hf y ↦ exists_le_stalk_comap f hf J h y

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Construction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

open Scheme Scheme.IdealSheafData

namespace Scheme.IdealSheafData

namespace Blowup

lemma hasFinal_sp (K : (Sp R).IdealSheafData) :
    HasFinal (P := K.blowupProblem) ⊤ := by
  obtain ⟨I,rfl⟩ := Sp.ideal_surjective K
  have h : Ideal.span (Set.range fun i : I ↦ i.1) = I := by simp
  refine hasFinal _ (covers_chartCondition _ (iSup_sp_ideal _ h)) fun a ↦ ?_
  obtain ⟨B,_,φ,hφ⟩ := IsBlowupRing.existence I a.1 a.2
  exact ⟨_,_,hφ.final⟩

lemma hasFinal_spec {R : CommRingCat.{u}} (K : (Spec R).IdealSheafData) :
    HasFinal (P := K.blowupProblem) ⊤ :=
  hasFinal_sp (R := R) K

end Blowup

theorem exists_isBlowup (I : X.IdealSheafData) : ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
    I.IsBlowup p := by
  obtain ⟨Y,p,h⟩ := Blowup.hasFinal_of_openCover (I := I) X.affineCover
    (fun _ ↦ Blowup.hasFinal_spec _)
  exact ⟨Y,p,(isBlowup_iff ..).mpr h⟩

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_AffineSpace
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up coordinate subspaces

We give explicit charts for blowing up a coordinate ideal in affine space.
The chart indexed by `i` in a set of coordinates `C` is again affine space,
mapping down by `AffineSpace.blow S C i`. The exceptional pulls back
to the `i`th coordinate ideal.

* `AffineSpace.blowCoords`: monomial substitution
* `IsBlowup.affineSpaceChart`: the open immersion
-/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

open Scheme IdealSheafData

universe u
variable {S X : Scheme.{u}} {n : Type u}

namespace Scheme.IdealSheafData.IsBlowup

open AffineSpace

variable [Finite n] {C : Set n} {p : X ⟶ 𝔸(n; S)}
  (h : (coordSpan S C).IsBlowup p) (i : n) (hi : i ∈ C)

instance instIsOpenImmersionAffineSpaceChart : IsOpenImmersion (h.affineSpaceChart i hi) :=
  (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).1

lemma range_affineSpaceChart :
    Set.range (h.affineSpaceChart i hi) = h.chart (coordIdeal_le S C hi) :=
  Set.ext (h.final.inclusion (final_blow S C hi) le_top _ (h.affineSpaceChart_fac i hi)).2

lemma exists_affineSpaceChart (x : X) :
    ∃ (i : n) (hi : i ∈ C), x ∈ Set.range (h.affineSpaceChart i hi) := by
  obtain ⟨⟨j,hj⟩,hj'⟩ := exists_le_stalk_comap _ h.isCartier
    (fun j : C ↦ coordIdeal S j.val) rfl x
  exact ⟨j,hj,by rw [h.range_affineSpaceChart]; exact hj'⟩

end Scheme.IdealSheafData.IsBlowup

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Smooth
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up smooth centers

Local chart formula and compatibility with changing the parameter base.
The chart proof reduces by smooth pullback to affine space.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData} {p : Y ⟶ X}
  {f : X ⟶ S}

section

lemma BC.of_open {ι : Type*} {C : Set ι} (g : Y ⟶ X) [IsOpenImmersion g]
    (y : Y) {P : Prop} {z : ι → X.Os (g y)}
    (h : BC (g ≫ f) y C (g.mapOs y ∘ z) P) :
    BC f (g y) C z P := by
  have hg : Function.Bijective (g.mapOs y) := ConcreteCategory.bijective_of_isIso (g.stalkMap y)
  obtain ⟨i,hi,v,e,hc,hf⟩ := h
  obtain ⟨w,rfl⟩ := hg.2.comp_left v
  exact ⟨i,hi,w,funext fun j ↦ hg.1 ((map_blowCoords ..).trans (congrFun e j)),
    hc.of_open, fun hp ↦ (hf hp).of_open⟩

variable {n : Type u} [Finite n] {C : Set n}

lemma bc_affineSpace {q : Y ⟶ 𝔸(n; S)}
    (h : (coordSpan S C).IsBlowup q) (y : Y) (P : Prop) :
    BC (q ≫ 𝔸(n; S) ↘ S) y C (fun j ↦ q.rawMap (raw S j) y) P := by
  obtain ⟨i,hi,x,rfl⟩ := h.exists_affineSpaceChart y
  apply BC.of_open (h.affineSpaceChart i hi) x
  rw [affineSpaceChart_fac_assoc, blow_over]
  refine ⟨i,hi,_,funext fun j ↦ ?_,(AffineSpace.chart x).coord,fun _ ↦ AffineSpace.chart x⟩
  rw [← blow_rawMap_apply, ← h.affineSpaceChart_fac i hi, Hom.comp_rawMap]
  rfl

end

variable {X' Y' : Scheme.{u}} {p' : Y' ⟶ X'}

def baseChangeMap (h : I.IsBlowup p) (g : X' ⟶ X) (h' : (I.comap g).IsBlowup p') :
    Y' ⟶ Y :=
  h.lift (p' ≫ g) (by rw [comap_comp]; exact h'.isCartier)

@[reassoc (attr := simp)]
lemma baseChangeMap_fac (h : I.IsBlowup p) (g : X' ⟶ X) (h' : (I.comap g).IsBlowup p') :
    h.baseChangeMap g h' ≫ p = p' ≫ g :=
  h.lift_fac ..

section

variable {n : Type u} [Finite n] {C : Set n}

lemma bc_smooth (a : X ⟶ 𝔸(n; S)) [Smooth a]
    (h : ((coordSpan S C).comap a).IsBlowup p) (y : Y)
    (P : Prop) (ha : P → a.EtaleAt (p y)) :
    BC (p ≫ a ≫ 𝔸(n; S) ↘ S) y C
      (fun j ↦ (p ≫ a).rawMap (raw S j) y) P := by
  obtain ⟨Z,q,hq⟩ := (coordSpan S C).exists_isBlowup
  let b := hq.baseChangeMap a h
  have e : b ≫ q = p ≫ a := hq.baseChangeMap_fac ..
  have sq := (hq.isPullback h e).flip
  rw [← Category.assoc, ← e, Category.assoc]
  simp only [Hom.comp_rawMap]
  exact (bc_affineSpace hq (b y) P).precomp ((a.smoothAt _).baseChange sq)
    (fun hp ↦ (ha hp).baseChange sq)

lemma _root_.AlgebraicGeometry.Scheme.Hom.Coord.exists_affineSpace_ideal
    {x : X} (z : n → X.Raw)
    (hc : f.Coord x (fun j ↦ z j x)) (hz : ∀ j, X.RegAt x (z j))
    (hf : FGAt x I.stalk)
    (hI : I.stalk x = Ideal.span (Set.range fun j : C ↦ z j.val x)) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      (∀ j, a.rawMap (raw S j) = U.ι.rawMap (z j)) ∧
      I.comap U.ι = (coordSpan S C).comap a := by
  have e := hf.eventually_eq (fgAt_span (s := fun j : C ↦ z j.val) (fun _ ↦ hz _)) hI
  have r := eventually_all.mpr (fun j ↦ (hz j).eventually)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ((e.and r).and (hc.eventually z hz))
  obtain ⟨a,ha,ea,hz'⟩ := Hom.exists_affineSpace_on_of_coord (f := f) ⟨U,ho⟩ z
    (fun j _ hy ↦ (hU hy).1.2 j) (fun _ hy ↦ (hU hy).2)
  refine ⟨_,hx,a,ha,ea,hz',ext_stalk fun y ↦ ?_⟩
  rw [stalk_comap, stalk_comap_coordSpan, (@hU (Opens.ι ⟨U,ho⟩ y) y.2).1.1, Ideal.map_span, ← Set.range_comp]
  simp only [hz']
  rfl

lemma bc_raw (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) (z : n → X.Raw)
    (hc : f.Coord (p y) (fun j ↦ z j (p y))) (hz : ∀ j, X.RegAt (p y) (z j))
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val (p y))) :
    BC (p ≫ f) y C (fun j ↦ p.rawMap (z j) y)
      (f.Chart (p y) (fun j ↦ z j (p y))) := by
  obtain ⟨U,hx,a,ha,ea,ez,e⟩ := hc.exists_affineSpace_ideal z hz hf hI
  let b := (p ⁻¹ᵁ U).ι
  let t : (p ⁻¹ᵁ U).toScheme := ⟨y,hx⟩
  let q := p ∣_ U
  have w : q ≫ U.ι = b ≫ p := (isPullback_morphismRestrict p U).w
  have hq : ((coordSpan S C).comap a).IsBlowup q := e ▸ h.restrict U
  have ex : U.ι (q t) = p y := by
    change (q ≫ U.ι) t = _
    rw [w]
    rfl
  have hae := (Hom.chart_iff_affineSpace U.ι a ea ez (q t)).mp
  rw [ex] at hae
  have hh := bc_smooth a hq t _ hae
  rw [ea, ← Category.assoc, w, Category.assoc] at hh
  simp only [Hom.comp_rawMap, RingHom.comp_apply, ez] at hh
  apply BC.of_open b t
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  rw [← RingHom.comp_apply, ← Hom.comp_rawMap, w, Hom.comp_rawMap]
  rfl

lemma bc_small (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : n → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    BC (p ≫ f) y C (p.mapOs y ∘ z) (f.Chart (p y) z) := by
  choose t ht et using fun j ↦ X.exists_regAt (z j)
  rw [← funext et] at hc hI ⊢
  exact bc_raw h y hf t hc ht hI

end

variable {ι : Type*} [Finite ι] {C : Set ι}

lemma bc (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    BC (p ≫ f) y C (p.mapOs y ∘ z) (f.Chart (p y) z) := by
  let b := equivShrink.{u} ι
  let D := b.symm ⁻¹' C
  have := Finite.of_injective _ b.symm.injective
  have e : Set.range (fun j : C ↦ z j.val) =
      Set.range (fun j : D ↦ z (b.symm j.val)) := by
    ext
    constructor
    · rintro ⟨⟨j,hj⟩,rfl⟩
      exact ⟨⟨b j, by simpa [D]⟩, congrArg z (b.symm_apply_apply _)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨_,j.2⟩,rfl⟩
  obtain ⟨i,hi,w,ew,hw,hf'⟩ := bc_small (C := D) h y hf (hc.reindex b.symm)
    (hI.trans (congrArg Ideal.span e))
  refine ⟨b.symm i,hi,w ∘ b,funext fun j ↦ ?_,hw.reindex b,
    fun h0 ↦ (hf' (h0.reindex b.symm)).reindex b⟩
  obtain ⟨k,rfl⟩ := b.symm.surjective j
  have he : (b.symm k ∈ C ∧ b.symm k ≠ b.symm i) ↔ (k ∈ D ∧ k ≠ i) :=
    and_congr Iff.rfl (not_congr b.symm.injective.eq_iff)
  unfold blowCoords
  have hk := congrFun ew k
  unfold blowCoords at hk
  split
  · rw [OAI.ite_eq_left (he.mp ‹_›)] at hk
    simpa using hk
  · rw [OAI.ite_eq_right (he.not.mp ‹_›)] at hk
    simpa using hk

/-- Coordinates at the center transform to coordinates on the blowup. -/
theorem exists_coord (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Coord (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    ∃ i ∈ C, ∃ w, blowCoords C i w = p.mapOs y ∘ z ∧ (p ≫ f).Coord y w ∧
      (I.comap p).stalk y = Ideal.span {w i} := by
  obtain ⟨i,hi,w,e,hw,-⟩ := bc h y hf hc hI
  exact ⟨i,hi,w,e,hw,exceptional_of_blowCoords y hI hi e⟩

theorem exists_chart (h : I.IsBlowup p) (y : Y)
    (hf : FGAt (p y) I.stalk) {z : ι → X.Os (p y)} (hc : f.Chart (p y) z)
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val)) :
    ∃ i ∈ C, ∃ w, blowCoords C i w = p.mapOs y ∘ z ∧ (p ≫ f).Chart y w ∧
      (I.comap p).stalk y = Ideal.span {w i} := by
  obtain ⟨i,hi,w,e,-,hw⟩ := bc h y hf hc.coord hI
  exact ⟨i,hi,w,e,hw hc,exceptional_of_blowCoords y hI hi e⟩

lemma exists_open (h : I.IsBlowup p) {y : Y} (hy : p y ∉ I.support) :
    ∃ V : Y.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ p) := by
  let U : X.Opens := ⟨I.support.carrierᶜ, I.support.isClosed.isOpen_compl⟩
  have := h.isIso_restrict U (fun _ hx ↦ hx)
  exact ⟨p ⁻¹ᵁ U,hy,by rw [← (isPullback_morphismRestrict p U).w]; infer_instance⟩

lemma etaleAt (h : I.IsBlowup p) {y : Y} (hy : p y ∉ I.support) : p.EtaleAt y := by
  obtain ⟨V,hv,hV⟩ := h.exists_open hy
  exact ((V.ι ≫ p).etaleAt ⟨y,hv⟩).of_open

lemma exceptional_coord (h : I.IsBlowup p) (hc : f.SmoothIdeal I) (y : Y)
    (hy : y ∈ (I.comap p).support) :
    ∃ a, (p ≫ f).Coord y (fun _ : Unit ↦ a) ∧ (I.comap p).stalk y = Ideal.span {a} := by
  rw [support_comap] at hy
  obtain ⟨n,_,z,hz,e⟩ := hc.coord (p y) hy
  replace e : I.stalk (p y) =
      Ideal.span (Set.range (z ∘ (Subtype.val : ↑(Set.univ : Set n) → n))) := by
    simpa [Set.range_comp] using e
  obtain ⟨i,-,w,-,hw,ew⟩ := h.exists_coord y (hc.fg.fgAt _) hz e
  exact ⟨w i, hw.restrict (Function.injective_of_subsingleton (fun _ ↦ i)), ew⟩

lemma smoothIdeal (h : I.IsBlowup p) (hc : f.SmoothIdeal I) :
    (p ≫ f).SmoothIdeal (I.comap p) where
  fg := h.isCartier.fg
  coord y hy := by
    obtain ⟨a,ha,e⟩ := h.exceptional_coord hc y hy
    exact ha.smoothIdeal_coord (by rw [Set.range_const, e])

lemma smoothAt (h : I.IsBlowup p) (hc : f.SmoothIdeal I)
    {y : Y} (hy : f.SmoothAt (p y)) : (p ≫ f).SmoothAt y := by
  by_cases he : y ∈ (I.comap p).support
  · exact (h.smoothIdeal hc).smoothAt he
  · rw [support_comap] at he
    exact (h.etaleAt he).smoothAt.comp hy

lemma smooth (h : I.IsBlowup p) (hc : f.SmoothIdeal I) [Smooth f] : Smooth (p ≫ f) :=
  Hom.smooth_iff_forall_smoothAt.mpr fun _ ↦ h.smoothAt hc (f.smoothAt _)

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_SNCBasic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

variable {E : κ → X.IdealSheafData}

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

variable {j : T ⟶ S}

lemma SNCAt.baseChange (sq : IsPullback i p f j) (h : f.SNCAt (i y) D) :
    p.SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.baseChange sq

lemma SNC.baseChange (sq : IsPullback i p f j) (h : f.SNC D) :
    p.SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).baseChange sq

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} {ι κ : Type*} {z : ι → A} {t : κ → A}

section Coord

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom g]

/-- Coordinate systems lift along local maps. -/
lemma FormalCoord.of_postcomp
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) :
    f.FormalCoord z := by
  refine (formalCoord_iff_surjective_evalPi hf ft g).mpr fun v => ?_
  obtain ⟨w, hw⟩ := h.surjective_evalPi (RingHom.id B) v
  exact ⟨Tangent.push (RingHom.id R) g rfl rfl w, hw⟩

open IsLocalRing

lemma UnramCoord.of_surjective (h : (g.comp f).UnramCoord (g ∘ z))
    (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) :
    f.UnramCoord (Sum.elim z t) := by
  let r := residue B
  rw [unramCoord_iff_injective_evalPi ft (r.comp g), injective_iff_map_eq_zero]
  intro v hv
  have ker_le : ker g ≤ ker v.dualHom := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have ht : t i ∈ ker g := hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
    exact mem_ker.mpr (TrivSqZeroExt.ext (by simp [mem_ker.mp ht]) (congrFun hv (.inr i)))
  let d := g.liftOfSurjective hg ⟨v.dualHom, ker_le⟩
  have e : d.comp g = v.dualHom := g.liftOfSurjective_comp ..
  obtain ⟨w, hw⟩ := Tangent.exists_dualHom (f := g.comp f) (x := r) d
    ((RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, e, Tangent.red_comp_dualHom]))
    (by rw [← RingHom.comp_assoc, e, Tangent.dualHom_comp, RingHom.comp_assoc])
  rw [← hw] at e
  have he (a : A) : w (g a) = v a :=
    congrArg TrivSqZeroExt.snd (RingHom.congr_fun e a)
  have : w = 0 := h.ext_tangent fun i => (he _).trans (congrFun hv (.inl i))
  rw [this] at he
  exact Tangent.ext fun a => (he a).symm

lemma FormalChart.extract_ker
    (h : (g.comp f).FormalChart (g ∘ z)) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ,
      f.FormalChart (Sum.elim z (t ∘ a)) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨a, ha⟩ := (h.formalCoord.of_postcomp hf ft).exists_chart_of_unramCoord ft
    (h.unramCoord.of_surjective ft hg hk)
  exact ⟨a, ha, ha.unramCoord.ker_eq_of_quotient h.formalCoord hg fg
    (fun i => hk.symm ▸ Ideal.subset_span ⟨_,rfl⟩)⟩

omit [IsLocalHom g] in
lemma FormalCoord.rdim_quotient (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    f.rdim = (g.comp f).rdim + Nat.card ι := by
  obtain ⟨u, hu⟩ := h.exists_chart ft
  rw [(hu.quotient hg hk).rdim_eq, Nat.card_fin, Nat.sub_add_cancel (h.card_le ft)]

lemma FormalChart.of_surjective
    (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalChart (Sum.elim z t) := by
  have := (h.formalCoord.of_postcomp hf ft).finite ft
  exact (h.unramCoord.of_surjective ft hg hk).chart hf ft (by rw [Nat.card_sum, ← h.rdim_eq]; exact le)

lemma FormalCoord.of_surjective
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord (Sum.elim z t) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose v hv using fun i => hg (u i)
  have h' : (g.comp f).FormalChart (g ∘ Sum.elim z v) := by
    convert hu using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ => rfl) hv)
  convert (h'.of_surjective hf ft hg hk le).formalCoord.restrict
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩) using 1
  all_goals try with_reducible_and_instances rfl
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma FormallySmooth.formalCoord_ker (h : (g.comp f).FormallySmooth)
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord t :=
  ((formalCoord_empty.mpr h).of_surjective (z := Empty.elim) hf ft hg hk le).restrict (e := Sum.inr) Sum.inr_injective

lemma FormallySmooth.extract_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - (g.comp f).rdim) → κ,
      f.FormalCoord (t ∘ a) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose z hz using fun i => hg (u i)
  have hc : (g.comp f).FormalChart (g ∘ z) := by convert hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact funext hz)
  have he := hc.extract_ker hf ft hg fg hk
  rw [Nat.card_fin] at he
  obtain ⟨a, ha, eq⟩ := he
  exact ⟨a, ha.formalCoord.restrict (e := Sum.inr) Sum.inr_injective, eq⟩

lemma FormallySmooth.exists_formalCoord_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG) :
    ∃ t : Fin (f.rdim - (g.comp f).rdim) → A,
      f.FormalCoord t ∧ ker g = Ideal.span (Set.range t) := by
  obtain ⟨a,h⟩ := h.extract_ker hf ft hg fg (t := ((↑) : ker g → A)) (by simp; exact (Ideal.span_eq _).symm)
  exact ⟨_,h⟩

end Coord
end RingHom

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma FPAt.fg_ker_mapOs {z : Z} (h : i.FPAt z) : (RingHom.ker (i.mapOs z)).FG := by
  rw [← i.stalk_ker]
  exact (fpAt_iff_fgAt_ker.mp h).fg

end FP
end Hom

namespace Hom

variable {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}
    {ι κ : Type*} {t : ι → X.Os (i z)} {s : κ → X.Os (i z)}

lemma Coord.closed (h : f.Coord (i z) t) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).SmoothAt z := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.formallySmooth_quotient (i.stalkMap_surjective z)
    ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_sum (h : f.Coord (i z) (Sum.elim t s)) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).Coord z (i.mapOs z ∘ s) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma SmoothAt.exists_coord_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    ∃ t : Fin (f.rdim (i z) - (i ≫ f).rdim z) → X.Os (i z),
      f.Coord (i z) t ∧ i.ker.stalk (i z) = Ideal.span (Set.range t) := by
  have hh := h.formal
  unfold rdim
  rw [comp_mapOs] at hh ⊢
  obtain ⟨t, ht, he⟩ := hh.exists_formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (h.fpAt.of_comp hf.fpAt).fg_ker_mapOs
  exact ⟨t, ⟨hf.fpAt, ht⟩, (i.stalk_ker z).trans he⟩

lemma smoothIdeal_ker_iff :
    f.SmoothIdeal i.ker ↔ Smooth (i ≫ f) ∧ ∀ z, f.SmoothAt (i z) := by
  have e := i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
  rw [smooth_iff_forall_smoothAt]
  constructor
  · intro h
    have : LocallyOfFinitePresentation i := fp_iff_fg_ker.mpr h.fg
    have hz (z : Z) : i z ∈ i.ker.support := e.ge ⟨z,rfl⟩
    refine ⟨fun z => ?_, fun z => h.smoothAt (hz z)⟩
    obtain ⟨_, _, _, hc, he⟩ := h.coord _ (hz z)
    exact hc.closed (fpAt ..) he
  · rintro ⟨h, hf⟩
    refine ⟨fp_iff_fg_ker.mp (fp_iff_forall_fpAt.mpr fun z =>
      (h z).fpAt.of_comp (hf z).fpAt), fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.le hx
    obtain ⟨_, hc, he⟩ := (h z).exists_coord_closed (hf z)
    exact hc.smoothIdeal_coord he

lemma smoothIdeal_iff {I : X.IdealSheafData} :
    f.SmoothIdeal I ↔ Smooth (I.subschemeι ≫ f) ∧ ∀ x ∈ I.support, f.SmoothAt x := by
  have e := I.subschemeι.support_ker.trans
    I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq
  rw [I.ker_subschemeι] at e
  conv_lhs => rw [← I.ker_subschemeι, smoothIdeal_ker_iff]
  exact and_congr_right fun _ => ⟨fun h x hx => by obtain ⟨z,rfl⟩ := e.le hx; exact h z,
    fun h z => h _ (e.ge ⟨z,rfl⟩)⟩

lemma _root_.RingHom.FormalCoord.of_same_span
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {p : R →+* A} {u : ι → A} {v : κ → A}
    (h : p.FormalCoord u) (ft : p.EssFiniteType)
    (hne : Ideal.span (Set.range u) ≠ ⊤) (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [_root_.Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    p.FormalCoord v := by
  let I := Ideal.span (Set.range u)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  exact (h.formallySmooth_quotient Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := I))).formalCoord_ker
    h.formallySmooth ft Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans he.symm)
    ((Nat.add_le_add_left hle _).trans (h.rdim_quotient ft Ideal.Quotient.mk_surjective Ideal.mk_ker).ge)

lemma Coord.of_same_span {x : X} {u : ι → X.Os x} {v : κ → X.Os x}
    (h : f.Coord x u) (hne : Ideal.span (Set.range u) ≠ ⊤)
    (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    f.Coord x v :=
  ⟨h.fpAt, h.formal.of_same_span h.fpAt.essFiniteType hne he hle⟩

end Hom

variable {ι κ : Type*} {x : X}

namespace IdealSheafData

lemma fgAt_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FGAt x (D i).stalk) : FGAt x (iSup D).stalk := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun I : X.IdealSheafData => FGAt x I.stalk) ?_
    (fun _ a _ b => ?_) (fun i _ => h i)
  · exact (fgAt_bot x).congr (Filter.Eventually.of_forall fun _ => (stalk_bot _).symm)
  · exact (a.sup b).congr (Filter.Eventually.of_forall fun _ => (stalk_sup ..).symm)

lemma fg_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, (D i).FG) : (iSup D).FG :=
  fg_iff.mpr fun _ => fgAt_iSup fun i => (h i).fgAt _

end IdealSheafData

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma SNCAt.exists_coord_range (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support) :
    ∃ t : κ → X.Os x, f.Coord x t ∧
      (∀ j, (D (e j)).stalk x = Ideal.span {t j}) ∧
      (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t) := by
  simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx
  obtain ⟨u, hu, hh⟩ := h.coord
  let p (j : κ) : active x D := ⟨_, hx j⟩
  have hp : Function.Injective p := fun _ _ h => he (congrArg (fun i => i.val) h)
  refine ⟨_, hu.restrict hp, fun j => hh (p j), ?_⟩
  rw [stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun j => hh (p j)

lemma SNC.smoothIdeal_range (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SmoothIdeal (⨆ j, D (e j)) := by
  have := h.finite
  have := Finite.of_injective _ he
  refine ⟨fg_iSup (fun _ => h.fg _), fun x hx => ?_⟩
  obtain ⟨_, hc, -, he⟩ := (h.sncAt x).exists_coord_range he hx
  exact hc.smoothIdeal_coord he

lemma SNC.smoothIdeal_mem (h : f.SNC D) (j : ι) : f.SmoothIdeal (D j) := by
  simpa using h.smoothIdeal_range (e := fun _ : Unit => j)
    (Function.injective_of_subsingleton _)

lemma SNCAt.stratum_range {σ : Type*} (h : f.SNCAt (i z) D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNCAt z (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ he
  have := Finite.of_injective _ hm
  have fp : i.FPAt z := fpAt_iff_fgAt_ker.mpr (by
    rw [hk]
    exact fgAt_iSup fun j => h.fgAt (e j))
  let E := fun j => (D (m j)).comap i
  let p : κ ⊕ active z E → ι := Sum.elim e (m ∘ Subtype.val)
  have hp : Function.Injective p :=
    Sum.elim_injective.mpr ⟨he, hm.comp Subtype.val_injective, fun a b => hne a b⟩
  have hx : i z ∈ (⨆ j, D (p j)).support := by
    have hx : i z ∈ (⨆ j, D (e j)).support := hk ▸ mem_support_image
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx ⊢
    refine Sum.rec hx fun j => ?_
    have hj : z ∈ ((D (m j)).comap i).support := j.2
    rw [support_comap] at hj
    exact hj
  obtain ⟨t, hc, ht, -⟩ := h.exists_coord_range hp hx
  have hc' : f.Coord (i z) (Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    convert hc using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))
  refine ⟨inferInstance, fun j => ((h.fgAt (m j)).comap i z).congr
      (Filter.Eventually.of_forall fun _ => (stalk_comap ..).symm),
    _, hc'.closed_sum fp ?_, fun j => ?_⟩
  · rw [hk, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun j => ht (.inl j)
  · rw [stalk_comap, (show (D (m j)).stalk (i z) = _ from ht (.inr j)),
      Ideal.map_span, Set.image_singleton]
    rfl

lemma SNC.stratum_range {σ : Type*} (h : f.SNC D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNC (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ hm
  exact snc_iff.mpr fun _ => (h.sncAt _).stratum_range he hm hne hk

lemma SNC.stratum_one (h : f.SNC D) (j : ι) (hk : i.ker = D j) :
    (i ≫ f).SNC (fun j' : {i // i ≠ j} => (D j'.val).comap i) :=
  h.stratum_range (e := fun _ : Unit => j) (Function.injective_of_subsingleton _)
    Subtype.val_injective (fun _ b => b.2.symm) (by simpa)

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Dim
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension of blowup in smooth setting -/

section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

universe u

variable {X Y E S : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {I : X.IdealSheafData}

lemma rdim (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (y : Y) (hf : f.SmoothAt (p y)) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  by_cases h : p y ∈ I.support
  · obtain ⟨ι,_,z,hz,e⟩ := hs.coord (p y) h
    obtain ⟨t,hc⟩ := hz.exists_chart
    rw [← range_sum z t] at e
    obtain ⟨_,_,_,_,hc',_⟩ := b.exists_chart y (hs.fg.fgAt _) hc e
    exact hc'.rdim_eq.trans hc.rdim_eq.symm
  · have he := b.etaleAt h
    rw [he.smoothAt.rdim_comp hf, he.rdim, zero_add]

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma RegAt.mem_unitOpen (h : X.RegAt x s) :
    x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨isUnit_of_mem_unitOpen, fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

lemma FGAt.quotBy {I J : IdealFamily X} [IsLocallyNoetherian X]
    (h : FGAt x I) (h' : FGAt x J) :
    FGAt x (fun y ↦ (I y).quotBy (J y)) :=
  (h.qcAt.quotBy h').fgAt

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsQuasiProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {ι : Type}

theorem IsVeryAmple.of_isomorphic {f : X ⟶ S} (h : L.IsVeryAmple f)
    (e : L.Isomorphic M) : M.IsVeryAmple f :=
  let ⟨_, _, _, i, j⟩ := h
  ⟨_, ‹_›, _, i, j.trans e⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line} {ι : Type}

theorem isVeryAmple_iff {f : X ⟶ S} :
    L.IsVeryAmple f ↔ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw) (h : L.Generates s),
      IsImmersion (prod.lift f h.hom) := by
  constructor
  · rintro ⟨σ, hσ, g, hg, e⟩
    obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
    exact ⟨σ, hσ, _, (PSpace.generates_pull_X g).scale u,
      by rwa [(PSpace.generates_pull_X g).scale_hom u, PSpace.generates_pull_X_hom g]⟩
  · rintro ⟨_, hσ, _, h, hg⟩
    exact ⟨_, hσ, _, hg, h.hom_lineMap⟩

variable {f : X ⟶ S}

theorem IsVeryAmple.isQuasiProjective [QuasiCompact f] (h : L.IsVeryAmple f) :
    IsQuasiProjective f :=
  let ⟨_, hσ, _, hi, _⟩ := h
  ⟨⟨_, hσ, _, hi⟩, inferInstance⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X S : Scheme.{0}} {L : X.Line} {f : X ⟶ S}

/-- A criterion for very ampleness over an affine. -/
theorem isVeryAmple_of_embedsChart [IsAffine S] [CompactSpace X]
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ L.EmbedsChart f s) :
    L.IsVeryAmple f := by
  obtain ⟨ι, _, s, hs, h⟩ := exists_generates_of_forall _ h
  choose U e aff B hb ht using h
  have ht' (i : ι) (b : B i) := ht i b b.property
  choose t hr eq using ht'
  let v : ι ⊕ (Σ i, B i) → X.Raw := Sum.elim s (fun p => t p.1 p.2)
  have hv : L.Generates v := by
    constructor
    · exact fun | .inl i => hs.reg i | .inr p => hr p.1 p.2
    · exact fun x => let ⟨i, hi⟩ := hs.exists_isUnit x; ⟨.inl i, hi⟩
  refine isVeryAmple_iff.mpr ⟨_, inferInstance, v, hv,
    IsImmersion.of_forall_exists_mem _ fun x => ?_⟩
  obtain ⟨i, hi⟩ := hs.exists_isUnit x
  have := hv.hasCoords.isClosedImmersion_restrict (aff i) (hb i) (.inl i) (e i)
    (fun b hmem => ⟨.inr ⟨i, ⟨b, hmem⟩⟩, eq i ⟨b, hmem⟩⟩)
  refine ⟨PSpace.relChart S (.inl i), ?_, inferInstance⟩
  change x ∈ prod.lift f hv.hom ⁻¹ᵁ PSpace.relChart S (.inl i)
  rw [PSpace.relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd]
  exact (hv.hasCoords.mem_chart (.inl i) x).mpr hi

/-! ## Segre -/

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology


variable {X Y S : Scheme.{0}} {L : X.Line}

variable {f : X ⟶ S}

/-! ## Very ample powers -/

section

variable [IsAffine S]

theorem eventually_embedsChart (f : X ⟶ S) [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {s : X.Raw} (hs : L.Reg s) (ha : IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L^n).EmbedsChart f (s^n) := by
  obtain ⟨B, hb⟩ := f.exists_sectionGenerators ha
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (eventually_all_finset B).mpr (fun b _ => hs.eventually_extend_func (X.regOn_rawOf _ b))]
    with n hn hi
  refine ⟨_, X.unitOpen_pow s hn.ne', ha, B, hb, fun b hmem => ?_⟩
  obtain ⟨w, hw, e, -⟩ := hi b hmem
  exact ⟨w, hw, fun x hx => by rw [e x hx, X.rawOf_apply b hx, Pi.pow_apply]⟩

theorem IsAmple.exists_isVeryAmple (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ d : ℕ, 0 < d ∧ (L^d).IsVeryAmple f := by
  have := h.compactSpace
  have := h.isSeparated
  obtain ⟨k, hk, ι, _, s, hg, ha⟩ := h.exists_generates
  obtain ⟨n, hn, hi⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr
    (fun i => eventually_embedsChart f (hg.reg i) (ha i)))).exists
  refine ⟨k*n, Nat.mul_pos hk hn, ?_⟩
  rw [pow_mul]
  refine isVeryAmple_of_embedsChart fun x => ?_
  obtain ⟨i, hx⟩ := hg.exists_isUnit x
  exact ⟨_, (hg.reg i).pow n, hx.pow _, hi i⟩

theorem IsAmple.isQuasiProjective (h : L.IsAmple) (f : X ⟶ S) [LocallyOfFiniteType f] :
    IsQuasiProjective f := by
  have := h.compactSpace
  obtain ⟨_, _, hd⟩ := h.exists_isVeryAmple f
  exact hd.isQuasiProjective

end

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem isQuasiProjective_iff_exists_isAmple :
    IsQuasiProjective f ↔ LocallyOfFiniteType f ∧ ∃ L : X.Line, L.IsAmple :=
  ⟨fun _ => ⟨IsQuasiProjective.locallyOfFiniteType f, IsQuasiProjective.exists_isAmple f⟩,
    fun ⟨_, _, h⟩ => h.isQuasiProjective f⟩

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity of blowups

In particular the blowup of a quasi-projective scheme
(over an affine base) in an ideal of finite type is projective
over the scheme.
-/

section
noncomputable section

open CategoryTheory Filter

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}


lemma exists_isAmple (h : I.IsBlowup p) (hf : I.FG)
    {L : X.Line} (ha : L.IsAmple) :
    ∃ N : Y.Line, N.IsAmple := by
  obtain ⟨M,e,hm,he⟩ := h.isCartier.exists_line
  obtain ⟨n,hn⟩ := ((h.isRelAmple hf hm he).eventually_isAmple ha).exists
  exact ⟨_,hn⟩

variable {S : Scheme.{0}} [IsAffine S]

lemma isQuasiProjective_comp (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsQuasiProjective (p ≫ f) := by
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple f
  have := h.proper hf
  have := IsQuasiProjective.locallyOfFiniteType f
  exact (isQuasiProjective_iff_exists_isAmple _).mpr ⟨inferInstance, h.exists_isAmple hf hL⟩

lemma isProjective (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsProjective p :=
  (isProjective_iff p).mpr
    ⟨(IsQuasiProjective.comp_iff p f).mp (h.isQuasiProjective_comp hf f), h.proper hf⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

/-! ## Total -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma horAux_succ (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.horAux h x (p+1) = (X (p+1)).reindex (by 
                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool
    (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible
    (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))))))))) ((T.d p).f _ (x p)) := rfl

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

lemma res_surjective (x : X) : Function.Surjective (X.res x) :=
  X.residue_surjective _

namespace Hom

variable (f : X ⟶ Y)

lemma mapRes_res (x : X) (r : Y.Os (f x)) :
    f.mapRes x (Y.res (f x) r) = X.res x (f.mapOs x r) := rfl

lemma pt_ptRes (x : X) :
    f.pt (X.ptRes x) = (Y.ptRes (f x)).map (f.mapRes x) :=
  Scheme.pt.ext (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm

lemma bijective_mapRes_of_surjective {x : X} (hf : Function.Surjective (f.mapOs x)) :
    Function.Bijective (f.mapRes x) := by
  refine ⟨(f.mapRes x).injective, fun k ↦ ?_⟩
  obtain ⟨a, rfl⟩ := res_surjective x k
  obtain ⟨r, rfl⟩ := hf a
  exact ⟨_, f.mapRes_res x r⟩

lemma bijective_mapRes [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapRes x) :=
  f.bijective_mapRes_of_surjective (SurjectiveOnStalks.stalkMap_surjective f x)

end Hom

end Scheme

open Scheme.pt

namespace Sp

attribute [local instance] AlgebraicGeometry.Sp.instIsPrimeCarrierOfAsIdeal
/-- Standard identification of the stalk. -/
def osEquiv (x : Sp R) : (Sp R).Os x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv

lemma osEquiv_raw (x : Sp R) (r : R) :
    osEquiv x (raw r x) = algebraMap R _ r := by
  apply (osEquiv x).symm.injective
  rw [RingEquiv.symm_apply_apply, raw_eq_germ]
  exact (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv x) r).symm

lemma osEquiv_ptOs (x : Sp R) (r : R) :
    osEquiv x (((Sp R).ptOs x).toRingHom r) = algebraMap R _ r := by
  rw [← raw_apply, osEquiv_raw]

lemma resEquiv_res (x : Sp R) (r : (Sp R).Os x) :
    resEquiv x ((Sp R).res x r) = IsLocalRing.residue _ (osEquiv x r) := rfl

lemma resEquiv_ptRes (x : Sp R) (r : R) :
    resEquiv x (((Sp R).ptRes x).toRingHom r) = algebraMap R _ r := by
  rw [Scheme.ptRes_def, toRingHom_map, RingHom.comp_apply, resEquiv_res, osEquiv_ptOs]
  rfl

lemma isLocalization_ptOs (x : Sp R) :
    letI := ((Sp R).ptOs x).toRingHom.toAlgebra
    IsLocalization.AtPrime ((Sp R).Os x) (x.asIdeal : Ideal R) := by
  let := ((Sp R).ptOs x).toRingHom.toAlgebra
  let e : (Sp R).Os x ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    { osEquiv x with commutes' := osEquiv_ptOs x }
  exact (IsLocalization.isLocalization_iff_of_algEquiv _ e).mpr inferInstance

end Sp

namespace Scheme.pt

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (i.mapRes x).comp (f.pt (Y.ptRes (i x))).toRingHom =
      ((i ≫ f).pt (X.ptRes x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← i.pt_ptRes, pt_comp]

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

/-- Residual transcendence degree. -/
def Scheme.Hom.resTrdeg (f : X ⟶ Sp k) (x : X) : ℕ∞ :=
  (f.pt (X.ptRes x)).toRingHom.trdegENat

lemma Scheme.Hom.resTrdeg_comp (i : X ⟶ Y) (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) + (i.mapRes x).trdegENat := by
  rw [resTrdeg, ← pt.mapRes_comp_pt_ptRes, RingHom.trdegENat_comp_field, resTrdeg]

lemma Scheme.Hom.resTrdeg_comp_of_isPreimmersion (i : X ⟶ Y) [IsPreimmersion i]
    (f : Y ⟶ Sp k) (x : X) :
    (i ≫ f).resTrdeg x = f.resTrdeg (i x) := by
  rw [resTrdeg_comp, RingHom.trdegENat_of_surjective (i.bijective_mapRes x).surjective, add_zero]

namespace Sp

lemma presentation (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    ∃ g : k →+* A, g.FiniteType ∧ map g = f := by
  let a : (Sp k).pt A := ⟨f⟩
  have e : map a.toRingHom = f := congrArg Scheme.pt.hom (pt_toRingHom a)
  exact ⟨_, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom a.toRingHom) |>.mp (show LocallyOfFiniteType (map _) from e.symm ▸ inferInstance), e⟩

set_option backward.isDefEq.respectTransparency false in
lemma height_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] (x : Sp A) :
    Order.height x = f.resTrdeg x := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  let P : Ideal A := x.asIdeal
  let q := algebraMap k (A ⧸ P)
  let j := algebraMap (A ⧸ P) P.ResidueField
  have e : (resEquiv x).toRingHom.comp ((map g).pt ((Sp A).ptRes x)).toRingHom = j.comp q := by
    rw [map_pt, toRingHom_pt]
    ext t
    change resEquiv x _ = j (algebraMap _ _ t)
    rw [RingHom.comp_apply, resEquiv_ptRes, IsScalarTower.algebraMap_apply k A (A ⧸ P)]
    exact IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField _
  have ej : j.trdegENat = 0 := by
    have := IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (A ⧸ P))
    rw [RingHom.trdegENat_algebraMap, trdeg_eq_zero, map_zero]
  have h := congrArg RingHom.trdegENat e
  rw [RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (show Function.Surjective (resEquiv x).toRingHom
      from (resEquiv x).surjective),
    RingHom.trdegENat_comp _ _ q.injective (IsFractionRing.injective ..),
    ej, add_zero, add_zero] at h
  rw [Scheme.Hom.resTrdeg, h, ← WithBot.coe_eq_coe, height_eq_ringKrullDim,
    Algebra.FiniteType.ringKrullDim_eq_trdeg k, RingHom.trdegENat_algebraMap]

lemma finite_affine (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f] :
    topologicalKrullDim (Sp A) < ⊤ := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  rw [topologicalKrullDim_sp]
  exact Algebra.FiniteType.ringKrullDim_lt_top k A

lemma altitude_affine [IsIntegral (Sp A)] (f : Sp A ⟶ Sp k) [LocallyOfFiniteType f]
    (x : Sp A) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) =
      topologicalKrullDim (Sp A) := by
  obtain ⟨g,hg,rfl⟩ := presentation f
  let := g.toAlgebra
  have : Algebra.FiniteType k A := hg
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp ‹_›
  rw [topologicalKrullDim_sp, ← Order.height_orderIso (specOrderIsoPrimeSpectrum _) x,
    ← Order.coheight_orderIso (specOrderIsoPrimeSpectrum _) x, add_comm]
  exact Algebra.FiniteType.height_add_coheight_eq k x

end Sp

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]

lemma strictMono_resTrdeg : StrictMono f.resTrdeg := by
  intro x y h
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  obtain ⟨b,rfl⟩ := (show y ⤳ i a from h.le).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [← i.resTrdeg_comp_of_isPreimmersion, ← i.resTrdeg_comp_of_isPreimmersion,
    ← Sp.height_affine, ← Sp.height_affine]
  refine Order.height_strictMono (i.lt_iff_of_isPreimmersion.mp h) ?_
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

lemma height_eq_resTrdeg (x : X) : Order.height x = f.resTrdeg x := by
  refine le_antisymm ?_ ?_
  · simpa using Order.height_le_height_apply_of_strictMono _ f.strictMono_resTrdeg x
  · obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
    rw [← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
    exact i.height_le_of_isPreimmersion _

lemma height_eq_trdeg (x : X) : Order.height x =
    (f.pt (X.ptRes x)).toRingHom.trdegENat :=
  f.height_eq_resTrdeg x

include f in
lemma height_lt_top (x : X) : Order.height x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [height_eq_resTrdeg f, ← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

include f in
lemma coheight_lt_top (x : X) : Order.coheight x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [coheight_eq_of_isOpenImmersion]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (coheight_le_dim a) (Sp.finite_affine (i ≫ f)))

include f
lemma height_add (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) + (i.mapRes y).trdegENat = Order.height y := by
  rw [height_eq_resTrdeg f, height_eq_resTrdeg (i ≫ f), resTrdeg_comp]

lemma height_apply_le (i : Y ⟶ X) [LocallyOfFiniteType i] (y : Y) :
    Order.height (i y) ≤ Order.height y :=
  (f.height_add i y).le.trans' le_self_add

lemma height_eq_of_isPreimmersion (i : Y ⟶ X) [IsPreimmersion i] [LocallyOfFiniteType i]
    (y : Y) :
    Order.height (i y) = Order.height y :=
  le_antisymm (f.height_apply_le i y) (i.height_le_of_isPreimmersion y)

lemma height_eq_of_isOpenImmersion (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    Order.height (i y) = Order.height y :=
  f.height_eq_of_isPreimmersion i y

lemma height_add_coheight [IsIntegral X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  have : Nonempty (Sp A) := ⟨a⟩
  have := isIntegral_of_isOpenImmersion i
  obtain ⟨η,hη⟩ := (show (⊤ : X) ⤳ i a from show i a ≤ ⊤ by exact le_top).mem_open i.isOpenEmbedding.isOpen_range
    (Set.mem_range_self a)
  rw [f.height_eq_of_isOpenImmersion, coheight_eq_of_isOpenImmersion,
    Sp.altitude_affine (i ≫ f), Scheme.dim_eq_height (x := η)]
  · rw [← f.height_eq_of_isOpenImmersion i, hη, Scheme.dim_eq_height (x := (⊤ : X)) (fun _ => le_top)]
  · intro b
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact le_top

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]
include f

/-- Codimension in any larger irreducible subset. -/
lemma altitude (y : X) (x : Set.Iic y) :
    Order.height x.val + Order.coheight x = Order.height y := by
  let I := vanishingIdeal (Closeds.closure {y})
  let i := I.subschemeι
  have hi (z : X) : z ∈ Set.range i ↔ z ≤ y := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  obtain ⟨η,hη⟩ := (hi y).mpr le_rfl
  obtain ⟨z,hz⟩ := (hi x.val).mpr x.property
  have hd : topologicalKrullDim I.subscheme = Order.height y := by
    rw [dim_eq_height (x := η), ← i.height_of_isClosedImmersion, hη]
    intro w
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact (hi _).mp (Set.mem_range_self _)
  let emb : I.subscheme ↪o Set.Iic y :=
    ⟨⟨fun w => ⟨i w,(hi _).mp (Set.mem_range_self _)⟩,
      fun _ _ e => i.isEmbedding.injective (congrArg (fun p : Set.Iic y => p.val) e)⟩,
      i.le_iff_of_isPreimmersion⟩
  let e := OrderIso.ofSurjective emb (fun p => by
    obtain ⟨w,hw⟩ := (hi _).mpr p.property
    exact ⟨w,Subtype.ext hw⟩)
  have h := (i ≫ f).height_add_coheight z
  rw [← i.height_of_isClosedImmersion, hz, ← Order.coheight_orderIso e,
    show e z = x from Subtype.ext hz, hd, WithBot.coe_eq_coe] at h
  exact h

lemma height_le_height_add_coheight {x y : X} (h : x ≤ y) :
    Order.height y ≤ Order.height x + Order.coheight x := by
  let a : Set.Iic y := ⟨x,h⟩
  rw [← f.altitude y a]
  exact add_le_add le_rfl (Order.coheight_le_coheight_apply_of_strictMono _
    (Subtype.strictMono_coe _) a)

/-- Choose a component of maximal dimension through x. -/
lemma exists_height_eq_height_add_coheight (x : X) :
    ∃ y, x ≤ y ∧ IsMax y ∧ Order.height y = Order.height x + Order.coheight x := by
  obtain ⟨p,hp,hℓ⟩ := Order.exists_series_of_coheight_eq_coe x
    (ENat.natCast_toNat (f.coheight_lt_top x).ne).symm
  let q := LTSeries.mk p.length (fun i => (⟨p i,p.strictMono.monotone (Fin.le_last _)⟩ :
    Set.Iic p.last)) (fun _ _ h => p.strictMono h)
  have he : (p.length : ℕ∞) = Order.coheight x := by
    rw [hℓ, ENat.natCast_toNat (f.coheight_lt_top x).ne]
  have hxy : x ≤ p.last := by rw [← hp]; exact p.head_le_last
  have ht : Order.height p.last = Order.height x + Order.coheight x := by
    refine le_antisymm (f.height_le_height_add_coheight hxy) ?_
    rw [← f.altitude p.last q.head, show q.head.val = x from hp, ← he]
    exact add_le_add le_rfl (Order.length_le_coheight_head (p := q))
  refine ⟨_,hxy,fun y h => ?_,ht⟩
  by_contra n
  have hlt := Order.height_strictMono (lt_of_le_not_ge h n) (f.height_lt_top _)
  rw [ht] at hlt
  exact hlt.not_ge (f.height_le_height_add_coheight (hxy.trans h))

/-- Dimension is height of the generic point on an irreducible scheme,
without reducedness. -/
lemma height_add_coheight_of_irreducible [IrreducibleSpace X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨y,_,hy,he⟩ := f.exists_height_eq_height_add_coheight x
  rw [← he]
  exact (dim_eq_height (x := y) (fun z => by
    have ht (w : X) : w ≤ genericPoint X :=
      (genericPoint_spec X).specializes trivial
    exact (ht z).trans (hy (ht y)))).symm

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Decompose
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

variable [IsLocallyNoetherian X]

lemma IsCartier.of_support_le (h : J.IsCartier) (hs : I.support ≤ J.support)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine ⟨I.fg, fun x => ?_⟩
  obtain ⟨a,ha⟩ := hp x
  obtain ⟨b,hb,he⟩ := h.exists_stalk x
  have g := stalk_mono (le_support_iff_le_vanishingIdeal.mp hs) x
  rw [vanishingIdeal_support, stalk_radical,ha,he] at g
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (g (Ideal.subset_span rfl))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hn
  exact ⟨a,(mul_mem_nonZeroDivisors.mp (hc.symm ▸ pow_mem hb n)).2,ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_DiffSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

@[ext]
structure DiffSh (P : PrelogSh A) where
  stalk (p : X.pt) : Diff (P.stalk p)
  open_const : A.sheets.Open (fun p => (stalk p).const)
  open_logConst : P.sheets.Open (fun p => (stalk p).logConst)
  chain_repr {p n u x du} : (stalk p).chain n u x du →
    ∃ (U : X.Obj) (y : X.ptOver U p) (s : A.Fam U) (t ds : Fin n → A.Fam U),
      A.Good s ∧ (∀ i, A.Good (t i)) ∧ (∀ i, A.Good (ds i)) ∧
      s p y = u ∧ (∀ i, t i p y = x i) ∧ (∀ i, ds i p y = du i) ∧
      ∀ q z, (stalk q).chain n (s q z) (fun i => t i q z) (fun i => ds i q z)

namespace DiffSh

variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

def Allows (D : DiffSh P) (E : DiffSh Q) (φ : P.Map Q a) : Prop :=
  ∀ p, (D.stalk (f p)).Allows (E.stalk p) (φ.stalk p)

/-! ## Basic presentations -/

@[implicit_reducible]
def constants (P : PrelogSh A) (c : ∀ p, A p → Prop) (l : ∀ p, P.M p → Prop)
    (hc : A.sheets.Open c) (hl : P.sheets.Open l) : DiffSh P where
  stalk p := Diff.constants _ (c p) (l p)
  open_const := hc
  open_logConst := hl
  chain_repr h := False.elim h

@[implicit_reducible]
def rel (φ : P.Map Q a) : DiffSh Q :=
  constants Q _ _ a.good.open_range φ.good.open_range

/-! ## Constants and relative maps -/

end DiffSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Forms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

lemma deriv_push : D.IsDeriv D.jet.push
    (fun x => Jet.up _ (D.delta x)) (fun x => Jet.up _ (D.tau x)) where
  add _ _ := by rw [map_add, map_add]
  mul := D.jet.push_mul
  log_mul _ _ := by rw [D.deriv0.log_mul, map_add]
  α x := D.jet.push_log (D.deriv0.α x)
  const h := by rw [D.deriv0.const h, map_zero]
  logConst h := by rw [D.deriv0.logConst h, map_zero]
  chain h := by
    obtain ⟨g, e, t⟩ := D.dd h
    exact D.jet.push_chain (D.deriv0.chain h) g e (fun i => D.deriv0.chain (t i))

def theta : Hom D.rawGA D.rawGA.jet := Exterior.lift _ D.deriv_push.lift

lemma theta_of (x) :
    D.theta.f (algebraMap A _ x) = D.jet.push x :=
  Exterior.lift_algebraMap ..

lemma theta_dx (x) :
    D.theta.f (D.delta x) = Jet.up _ (D.delta x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dx x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dx x))

lemma theta_tau (x) :
    D.theta.f (D.tau x) = Jet.up _ (D.tau x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dlog x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dlog x))

lemma jet_sec (w : D.rawGA) : Eps.re (D.theta.f w) = w := by
  induction w using D.raw_induction with
  | of x => rw [theta_of]; rfl
  | Dx x => rw [theta_dx]; rfl
  | Dlog x => rw [theta_tau]; rfl
  | mul _ _ h k => rw [map_mul, Eps.re_mul, h, k]
  | add _ _ h k => rw [map_add, Eps.re_add, h, k]

def wkD : D.rawGA →+ D.rawGA := D.theta.jetD

lemma wkD_isD : D.rawGA.IsD D.wkD :=
  D.theta.jetD_isD D.jet_sec

lemma wkD_of (x) : D.wkD (algebraMap A _ x) = D.delta x :=
  congrArg Eps.im (D.theta_of x)

lemma wkD_Dx (x) : D.wkD (D.delta x) = 0 :=
  congrArg Eps.im (D.theta_dx x)

lemma wkD_Dlog (x) : D.wkD (D.tau x) = 0 :=
  congrArg Eps.im (D.theta_tau x)

lemma wkD_sq (w : D.rawGA) : D.wkD (D.wkD w) = 0 := by
  induction w using D.raw_induction with
  | of x => rw [wkD_of, wkD_Dx]
  | Dx x => rw [wkD_Dx, map_zero]
  | Dlog x => rw [wkD_Dlog, map_zero]
  | mul _ _ h k => rw [D.wkD_isD.d_d_mul, h, k, zero_mul, mul_zero, add_zero]
  | add _ _ h k => rw [map_add, map_add, h, k, add_zero]

section

/-- De Rham algebra. -/
@[implicit_reducible] def cdga := D.wkD_isD.cdga D.wkD_sq

instance instAlgebraCarrierCdga : Algebra A D.cdga := inferInstanceAs (Algebra A D.rawGA)
instance instModulePieceCdga {i} : Module A (D.cdga.Piece i) := inferInstanceAs (Module A (D.rawGA.Piece i))
instance instAlgebraDeg0Cdga : Algebra A D.cdga.deg0 := inferInstanceAs (Algebra A D.rawGA.deg0)

abbrev Forms := D.cdga.carrier

def of : A →+* D.Forms := algebraMap A _

def ι : D.Omega →ₗ[A] D.Forms := Exterior.ι A

def Dx : A →+ D.Forms := D.ι.toAddMonoidHom.comp D.dx

def Dlog (x : P.M) : D.Forms := D.ι (D.dlog x)

def base : A ≃+* D.cdga.deg0 := Exterior.base _ _

def gen : D.Omega ≃ₗ[A] D.cdga.Piece 1 := Exterior.gen _ _

def dx₁ : A →+ D.cdga.Piece 1 := D.gen.toLinearMap.toAddMonoidHom.comp D.dx

def dlog₁ (x : P.M) : D.cdga.Piece 1 := D.gen (D.dlog x)

@[simp, norm_cast] lemma coe_smul {i} (x : A) (w : D.cdga.Piece i) :
    (x • w : D.cdga.Piece i).val = x • w.val := rfl

@[simp] lemma algebraMap_of : algebraMap A D.cdga = D.of := rfl

@[simp] lemma algebraMap_base : algebraMap A D.cdga.deg0 = D.base.toRingHom := rfl

@[simp] lemma coe_base (x) : (D.base x : D.cdga) = D.of x := rfl
@[simp] lemma coe_gen (w) : (D.gen w : D.cdga) = D.ι w := rfl
@[simp] lemma coe_dx₁ (x) : (D.dx₁ x : D.cdga) = D.Dx x := rfl
@[simp] lemma coe_dlog₁ (x) : (D.dlog₁ x : D.cdga) = D.Dlog x := rfl

@[simp] lemma gen_dx (x) : D.gen (D.dx x) = D.dx₁ x := rfl
@[simp] lemma gen_dlog (x) : D.gen (D.dlog x) = D.dlog₁ x := rfl
@[simp] lemma ι_dx (x) : D.ι (D.dx x) = D.Dx x := rfl
@[simp] lemma ι_dlog (x) : D.ι (D.dlog x) = D.Dlog x := rfl

lemma smul_def (x : A) (w : D.Forms) : x • w = D.of x * w := Algebra.smul_def x w

@[simp] lemma base_smul (x) (w : D.Forms) : D.base x • w = x • w := (D.smul_def x w).symm

@[simp] lemma base_smul_piece (x) {i} (w : D.cdga.Piece i) : D.base x • w = x • w :=
  Piece.ext (D.base_smul x w.val)

lemma ι_injective : Function.Injective D.ι := Exterior.ι_injective ..

lemma isDeriv₁ : D.IsDeriv D.base.toRingHom D.dx₁ D.dlog₁ :=
  D.isDeriv.map (Exterior.genSL _ _)

lemma Dlog_mul (x y) : D.Dlog (x * y) = D.Dlog x + D.Dlog y :=
  congrArg Piece.val (D.isDeriv₁.log_mul x y)

lemma Dx_α (x) : D.Dx (P.α x) = D.of (P.α x) * D.Dlog x :=
  congrArg Piece.val (D.isDeriv₁.α x)

@[elab_as_elim]
lemma forms_induction {p : D.Forms → Prop} (w : D.Forms)
    (of : ∀ x, p (D.of x)) (Dx : ∀ x, p (D.Dx x)) (Dlog : ∀ x, p (D.Dlog x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w :=
  D.raw_induction w of Dx Dlog mul add

lemma ga_ext {T : GA} {φ ψ : Hom D.cdga T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (Dx : ∀ x, φ.f (D.Dx x) = ψ.f (D.Dx x))
    (Dlog : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  Hom.ext fun w => D.forms_induction w of Dx Dlog
    (by intros; rw [map_mul, map_mul]; congr 1)
    (by intros; rw [map_add, map_add]; congr 1)

namespace IsDeriv

variable {D} {T : GA} {f : A →+* T.deg0} {δ : A → T.Piece 1} {τ : P.M → T.Piece 1}

/-- Extend to a graded algebra map. -/
def gaLift (h : D.IsDeriv f δ τ) : Hom D.cdga T := Exterior.lift f h.lift

@[simp] lemma gaLift_of (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.of x) = f x :=
  Exterior.lift_algebraMap ..

@[simp] lemma gaLift_ι (h : D.IsDeriv f δ τ) (w) :
    h.gaLift.f (D.ι w) = h.lift w :=
  Exterior.lift_ι ..

@[simp] lemma gaLift_Dx (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dx x) = δ x := by
  rw [← ι_dx, gaLift_ι, lift_dx]

@[simp] lemma gaLift_Dlog (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dlog x) = τ x := by
  rw [← ι_dlog, gaLift_ι, lift_dlog]

end IsDeriv

@[simp] lemma d_of (x) : D.cdga.d (D.of x) = D.Dx x := D.wkD_of x
@[simp] lemma d_Dx (x) : D.cdga.d (D.Dx x) = 0 := D.wkD_Dx x
@[simp] lemma d_Dlog (x) : D.cdga.d (D.Dlog x) = 0 := D.wkD_Dlog x

@[simp] lemma of_mem (x) : D.of x ∈ D.cdga.deg 0 := (D.base x).property
@[simp] lemma ι_mem (w) : D.ι w ∈ D.cdga.deg 1 := (D.gen w).property
@[simp] lemma Dx_mem (x) : D.Dx x ∈ D.cdga.deg 1 := (D.dx₁ x).property
@[simp] lemma Dlog_mem (x) : D.Dlog x ∈ D.cdga.deg 1 := (D.dlog₁ x).property

@[simp] lemma sign_of (x) : D.cdga.sign (D.of x) = D.of x :=
  D.cdga.sign_deg_zero (D.of_mem x)
@[simp] lemma sign_Dx (x) : D.cdga.sign (D.Dx x) = -D.Dx x :=
  D.cdga.sign_deg_one (D.Dx_mem x)
@[simp] lemma sign_Dlog (x) : D.cdga.sign (D.Dlog x) = -D.Dlog x :=
  D.cdga.sign_deg_one (D.Dlog_mem x)

@[simp] lemma diff_base (x) : D.cdga.diff (show (0 : ℤ) + 1 = 1 from rfl) (D.base x) = D.dx₁ x :=
  Piece.ext (D.d_of x)

@[simp] lemma Dx_eq_zero (x) : D.Dx x = 0 ↔ D.dx x = 0 := map_eq_zero_iff _ D.ι_injective
@[simp] lemma Dlog_eq_zero (x) : D.Dlog x = 0 ↔ D.dlog x = 0 := map_eq_zero_iff _ D.ι_injective

lemma Dx_chain {n u x du} (h : D.chain n u x du) :
    D.Dx u = ∑ i, D.of (du i) * D.Dx (x i) := by
  rw [← ι_dx, D.dx_chain h, map_sum]
  simp only [map_smul, D.smul_def, ι_dx]

/-! ## Universal property -/

variable {T : CDGA}

lemma hom_ext {φ ψ : D.cdga.Hom T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (log : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  CDGA.Hom.toGA_injective (D.ga_ext of (by
    intro x
    rw [← d_of, φ.map_d, ψ.map_d, of]) log)

lemma map_d_of_gaHom (φ : Hom D.cdga T)
    (of : ∀ x, φ.f (D.Dx x) = T.d (φ.f (D.of x)))
    (log : ∀ x, T.d (φ.f (D.Dlog x)) = 0)
    (w : D.Forms) : φ.f (D.cdga.d w) = T.d (φ.f w) := by
  induction w using D.forms_induction with
  | of x => rw [d_of, of]
  | Dx x => rw [d_Dx, of, CDGA.d_d, map_zero]
  | Dlog x => rw [d_Dlog, map_zero, log]
  | mul _ _ h k =>
    rw [CDGA.d_mul, map_add, map_mul, map_mul, φ.map_sign, h, k, map_mul, CDGA.d_mul]
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]

/-- Data defining a CDGA morphism. -/
structure IsMap (T : CDGA) (f : A →+* T) (τ : P.M → T) : Prop where
  mem x : f x ∈ T.deg 0
  log_mem x : τ x ∈ T.deg 1
  closed x : T.d (τ x) = 0
  log_mul (x y) : τ (x*y) = τ x + τ y
  α x : T.d (f (P.α x)) = f (P.α x) * τ x
  const {x} : D.const x → T.d (f x) = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → T.d (f u) = ∑ i, f (du i) * T.d (f (x i))

namespace IsMap

variable {D} {f : A →+* T} {τ : P.M → T}

lemma isDeriv (h : D.IsMap T f τ) :
    D.IsDeriv (T.toDeg0 f h.mem) (fun x => (⟨_, T.d_mem (h.mem x)⟩ : T.Piece 1))
      (fun x => ⟨_, h.log_mem x⟩) where
  add x y := Piece.ext (show T.d (f (x+y)) = _ by rw [map_add, map_add]; rfl)
  mul x y := by
    apply Piece.ext
    show T.d (f (x*y)) = f x * T.d (f y) + f y * T.d (f x)
    rw [map_mul, T.d_mul, T.sign_deg_zero (h.mem _), add_comm, T.comm_deg_zero (h.mem y)]
  log_mul _ _ := Piece.ext (h.log_mul ..)
  α _ := Piece.ext (h.α _)
  const c := Piece.ext (h.const c)
  logConst c := Piece.ext (h.logConst c)
  chain c := by apply Piece.ext; rw [Piece.val_sum]; exact h.chain c

/-- CDGA map by universal property. -/
def lift (h : D.IsMap T f τ) : D.cdga.Hom T where
  toGA := h.isDeriv.gaLift
  map_d := D.map_d_of_gaHom _ (fun x => by
      rw [IsDeriv.gaLift_Dx, IsDeriv.gaLift_of]
      rfl)
    (fun x => by rw [IsDeriv.gaLift_Dlog]; exact h.closed x)

@[simp] lemma lift_of (h : D.IsMap T f τ) (x) : h.lift.f (D.of x) = f x :=
  h.isDeriv.gaLift_of x

@[simp] lemma lift_Dx (h : D.IsMap T f τ) (x) : h.lift.f (D.Dx x) = T.d (f x) :=
  h.isDeriv.gaLift_Dx x

@[simp] lemma lift_Dlog (h : D.IsMap T f τ) (x) : h.lift.f (D.Dlog x) = τ x :=
  h.isDeriv.gaLift_Dlog x

end IsMap

/-! ## Functoriality -/

variable {D} {B C : Type*} [CommRing B] [CommRing C]
variable {Q : Prelog B} {R : Prelog C} {E : Diff Q} {F : Diff R}
variable {f : A →+* B} {g : B →+* C} {φ : P.Hom Q f} {ψ : Q.Hom R g}

/-- Graded-algebra map given a semilinear map on 1-forms. -/
def gaMap (l : D.Omega →ₛₗ[f] E.Omega) : Hom D.cdga E.cdga := Exterior.map l

@[simp] lemma gaMap_of (l : D.Omega →ₛₗ[f] E.Omega) (x) :
    (gaMap l).f (D.of x) = E.of (f x) :=
  Exterior.map_algebraMap l x

@[simp] lemma gaMap_ι (l : D.Omega →ₛₗ[f] E.Omega) (w) :
    (gaMap l).f (D.ι w) = E.ι (l w) :=
  Exterior.map_ι l w

namespace Allows

def map (h : D.Allows E φ) : D.cdga.Hom E.cdga where
  toGA := gaMap h.omegaMap
  map_d := D.map_d_of_gaHom _
    (by intro; rw [gaMap_of, d_of, ← ι_dx, gaMap_ι, omegaMap_dx, ι_dx])
    (by intro; rw [← ι_dlog, gaMap_ι, omegaMap_dlog, ι_dlog, d_Dlog])

@[simp] lemma map_of (h : D.Allows E φ) (x) : h.map.f (D.of x) = E.of (f x) :=
  gaMap_of h.omegaMap x

@[simp] lemma map_ι (h : D.Allows E φ) (w) : h.map.f (D.ι w) = E.ι (h.omegaMap w) :=
  gaMap_ι h.omegaMap w

@[simp] lemma map_Dx (h : D.Allows E φ) (x) : h.map.f (D.Dx x) = E.Dx (f x) := by
  rw [← ι_dx, map_ι, omegaMap_dx, ι_dx]

@[simp] lemma map_Dlog (h : D.Allows E φ) (x) :
    h.map.f (D.Dlog x) = E.Dlog (φ.map x) := by
  rw [← ι_dlog, map_ι, omegaMap_dlog, ι_dlog]

@[simp] lemma map_base (h : D.Allows E φ) (x) :
    h.map.f0 (D.base x) = E.base (f x) :=
  Piece.ext (h.map_of x)

def pieceMap (h : D.Allows E φ) (i) : D.cdga.Piece i →ₛₗ[f] E.cdga.Piece i :=
  Exterior.component h.omegaMap i

@[simp] lemma coe_pieceMap (h : D.Allows E φ) (i) (w) :
    (h.pieceMap i w : E.cdga) = h.map.f w := rfl

@[simp] lemma pieceMap_base (h : D.Allows E φ) (x) :
    h.pieceMap 0 (D.base x) = E.base (f x) :=
  h.map_base x

@[simp] lemma pieceMap_gen (h : D.Allows E φ) (w) :
    h.pieceMap 1 (D.gen w) = E.gen (h.omegaMap w) :=
  Piece.ext (h.map_ι w)

@[simp] lemma pieceMap_dx₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dx₁ x) = E.dx₁ (f x) :=
  Piece.ext (h.map_Dx x)

@[simp] lemma pieceMap_dlog₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dlog₁ x) = E.dlog₁ (φ.map x) :=
  Piece.ext (h.map_Dlog x)

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_FormsSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf of differential forms

For `D : DiffSh P`, `D.cdga` has stalks the corresponding de Rham CDGAs.
The sheets are constructed here by the coalgebra method (the universal
property lifts the necessary coaction from generators). The characterization
is regularity of the generators. We give a universal property to map to
other CDGA sheaves; in particular we get functoriality via `Allows`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X}
variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

/-! ## Construction via coalgebras -/

open Site (G)

variable (D)

abbrev stalkCDGA (p : X.pt) := (D.stalk p).cdga

abbrev stalkForms (p : X.pt) := (D.stalk p).Forms

def u (p) : A p →+* G D.stalkForms p :=
  (G.mapRingHom fun q => (D.stalk q).of).comp {
    __ := A.sheets.coactAddHom p
    map_one' := A.sheets.global_one.coact p
    map_mul' := (Sheets.HasMul.mul (a := A.sheets)).coact p }

lemma u_apply (p) (x : A p) :
    D.u p x = G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) := rfl

lemma d_u (p) (x : A p) :
    (G.cdga D.stalkCDGA p).d (D.u p x) =
      G.map (fun q => (D.stalk q).Dx) (A.sheets.coact p x) := by
  rw [u_apply, G.cdga_d, G.map_map]
  change G.map (fun q y => (D.stalk q).cdga.d ((D.stalk q).of y)) _ = _
  simp

lemma germ_sum {p : X.pt} {U : X.Obj} {I : Type*} [Fintype I]
    (w : I → X.Fam D.stalkForms U) (y : X.ptOver U p) :
    (∑ i, G.germ (w i) y) = G.germ (fun q z => ∑ i, w i q z) y := by
  refine (map_sum (G.germAddHom y) w Finset.univ).symm.trans ?_
  exact G.germ_congr (fun _ _ => by simp)

lemma map_eq_zero {L : X.pt → Type*} {S : ∀ q, L q → Prop} {p} {x : G L p}
    (hx : G.Pred S x) (f : ∀ q, L q → D.stalkForms q)
    (hf : ∀ q y, S q y → f q y = 0) :
    G.map f x = 0 := by
  induction x, hx using G.Pred.inductionOn with
  | of_germ _ _ y h =>
    rw [G.map_germ, ← G.germ_zero y]
    exact G.germ_congr fun q z => hf q _ (h q z)

lemma coalgebra_map (p) :
    (D.stalk p).IsMap (G.cdga D.stalkCDGA p) (D.u p)
      (fun x => G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x)) where
  mem x :=
    (G.pred_true (A.sheets.coact p x)).map (fun q _ _ => (D.stalk q).of_mem _)
  log_mem x :=
    (G.pred_true (P.sheets.coact p x)).map (fun q _ _ => (D.stalk q).Dlog_mem _)
  closed x := by
    rw [G.cdga_d, G.map_map]
    exact D.map_eq_zero (G.pred_true _) _ (fun q _ _ => (D.stalk q).d_Dlog _)
  log_mul x y := by
    rw [P.hasMul.mul.coact]
    induction P.sheets.coact p x, P.sheets.coact p y using G.inductionOn₂
    rw [G.map₂_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_add]
    exact G.germ_congr (fun q _ => (D.stalk q).Dlog_mul ..)
  α x := by
    rw [d_u, u_apply, P.good.coact]
    induction P.sheets.coact p x using G.inductionOn
    rw [G.map_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_mul]
    exact G.germ_congr (fun q _ => (D.stalk q).Dx_α _)
  const h := by
    rw [d_u]
    exact D.map_eq_zero (D.open_const.coact h) _
      (fun q _ c => ((D.stalk q).Dx_eq_zero _).mpr ((D.stalk q).dx_const c))
  logConst h := D.map_eq_zero (D.open_logConst.coact h) _
    (fun q _ c => ((D.stalk q).Dlog_eq_zero _).mpr ((D.stalk q).dlog_const c))
  chain {n u x du} h := by
    obtain ⟨_,y,s,t,ds,hs,ht,hd,rfl,e₁,e₂,ch⟩ := D.chain_repr h
    rw [← funext e₁, ← funext e₂]
    rw [d_u, A.sheets.coact_good hs, G.map_germ]
    refine (G.germ_congr (fun q z => (D.stalk q).Dx_chain (ch q z))).trans ?_
    refine (D.germ_sum (fun i q z => (D.stalk q).of (ds i q z) *
        (D.stalk q).Dx (t i q z)) y).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => by
      rw [d_u, u_apply, A.sheets.coact_good (ht i), A.sheets.coact_good (hd i),
        G.map_germ, G.map_germ, ← G.germ_mul]

def coaction (p) : (D.stalkCDGA p).Hom (G.cdga D.stalkCDGA p) :=
  (D.coalgebra_map p).lift

abbrev coactionFn (p) : D.stalkForms p → G D.stalkForms p :=
  (D.coaction p).f

lemma coaction_of (p) (x) :
    D.coactionFn p ((D.stalk p).of x) =
      G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) :=
  (D.coalgebra_map p).lift_of x

lemma coaction_Dlog (p) (x) :
    D.coactionFn p ((D.stalk p).Dlog x) =
      G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x) :=
  (D.coalgebra_map p).lift_Dlog x

section

variable {L : X.pt → Type*} (a : Sheets L) (i : ∀ p, L p → D.stalkForms p)
variable (hi : ∀ p x, D.coactionFn p (i p x) = G.map i (a.coact p x))

include hi

lemma counit (p x) : G.extract (D.coactionFn p (i p x)) = i p x := by
  rw [hi, G.extract_map, a.isCoaction_coact.counit]

lemma coassoc (p x) :
    G.dup (D.coactionFn p (i p x)) = G.map D.coactionFn (D.coactionFn p (i p x)) := by
  rw [hi, G.dup_map, a.isCoaction_coact.coassoc, G.map_map, G.map_map]
  simp only [hi]

end

lemma isCoaction : G.IsCDGACoaction D.coaction where
  counit p := (D.stalk p).hom_ext
    (D.counit A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.counit P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)
  coassoc p := (D.stalk p).hom_ext
    (D.coassoc A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.coassoc P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)

def build : CDGASh X := .ofCoalgebra D.coaction D.isCoaction

def sheets : Sheets (fun p => D.stalkCDGA p) := D.build.sheets

section

/-- Sheaf of de Rham CDGAs. -/
abbrev cdga : CDGASh X where
  stalk p := (D.stalk p).cdga
  sheets := D.sheets
  additive := by exact D.build.additive
  hasMul := by exact D.build.hasMul
  open_deg := by exact D.build.open_deg
  map_sign := by exact D.build.map_sign
  map_d := by exact D.build.map_d

/-! ## Universal property -/

/-! ## Pieces as modules -/

end

end OAI.NumberTheory.Transcendence.DiffSh
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Coact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement coaction on rings and modules

Fix a sheaf of rings `R`, with its coaction (`RingSh.coact`). The structure
of an R-module sheaf can also be encoded as a compatible coaction on the
family of stalk modules, semilinear over `R.coact`. We use this to give:

* The constructor `ModSh.ofCoact`;
* A coaction test based on generators;
* A sheaf morphism test based on generators (`ModSh.map_of_span`).

Indeed, compatibility with coaction is a semilinear condition.
This is useful for algebraic constructions such as tensor products.

Here `Geo.Log.AssocSh` is imported for the already established ring coaction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
variable {X : Site} {Y : Site}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : X.pt → Type*} [∀ p, Semiring (S p)]
  {B : X.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {p : X.pt}

variable {σ : ∀ p, R p →+* S p} (u : ∀ p, A p →ₛₗ[σ p] B p)

def mapLinear : G A p →ₛₗ[mapRingHom (p := p) σ] G B p where
  __ := mapAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := by
    intro r a
    change map (fun p ↦ u p) _ = map (fun p ↦ σ p) _ • map (fun p ↦ u p) _
    induction r, a using inductionOn₂
    simp [← germ_smul, LinearMap.map_smulₛₗ]

lemma mapLinear_apply (a : G A p) : mapLinear u a = map (fun p ↦ u p) a := rfl

end

end Site.G

namespace Geom

variable (f : Geom X Y)
  {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : Y.pt → Type*} [∀ p, Semiring (S p)]
  {B : Y.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {σ : ∀ p, S (f p) →+* R p} (u : ∀ p, B (f p) →ₛₗ[σ p] A p)
  {p : X.pt}

def gOverLinear : G B (f p) →ₛₗ[f.gOverRingHom (p := p) σ] G A p where
  __ := f.gOverAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := f.gOver_map₂ (fun p ↦ σ p) (fun p ↦ u p) (fun p ↦ u p)
    (fun _ ↦ (· • ·)) (fun _ ↦ (· • ·)) (fun p ↦ (u p).map_smulₛₗ)

end Geom

variable {R : RingSh X}

lemma RingSh.extract_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).extract = r := R.sheets.extract_coact p r

lemma RingSh.dup_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).dup = G.mapRingHom R.coact (R.coact p r) := R.sheets.dup_coact p r

namespace ModSh

def coact (M : ModSh R) (p : X.pt) : M p →ₛₗ[R.coact p] G M p where
  __ := M.sheets.coactAddHom p
  map_smul' := by
    have h : R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
      fun _ _ _ ↦ M.good_smul
    exact h.coact p

lemma coact_apply (M : ModSh R) (p : X.pt) (x : M p) :
    M.coact p x = M.sheets.coact p x := rfl

section Constructor

variable {A : X.pt → Type*} [∀ p, AddCommGroup (A p)] [∀ p, Module (R p) (A p)]
  (δ : ∀ p, A p →ₛₗ[R.coact p] G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : ModSh R :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hsmul : R.sheets.Map₂ a a (fun _ ↦ (· • ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ (δ p).map_smulₛₗ)
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_smul := fun hx ↦ hsmul hx }

/-- Construct a module sheaf from a semilinear comonad coaction on a
family of modules. -/
abbrev ofCoact : ModSh R :=
  { ofCoactCore δ h with
    stalk := A
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

lemma coact_ofCoact (p : X.pt) : (ofCoact δ h).coact p = δ p :=
  LinearMap.ext fun x ↦ congrFun (congrFun (Sheets.coact_ofCoalgebra _ h) p) x

/-- The coaction axioms on a single element. -/
def CoherentAt {p : X.pt} (x : A p) : Prop :=
  (δ p x).extract = x ∧ (δ p x).dup = G.mapLinear δ (δ p x)

lemma coherentAt_of_map {B : X.pt → Type*} (b : Sheets B) (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x)) (p : X.pt) (x : B p) :
    CoherentAt δ (g p x) :=
  ⟨by simp [hg], by
    rw [hg, G.mapLinear_apply, G.dup_map, b.dup_coact, G.map_map, G.map_map]
    simp_rw [hg]⟩

lemma coherentAt_zero (p : X.pt) : CoherentAt δ (0 : A p) := by simp [CoherentAt]

lemma CoherentAt.add {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x y : A p} (hx : CoherentAt δ x) (hy : CoherentAt δ y) :
    CoherentAt δ (x + y) :=
  ⟨by rw [map_add, G.extract_add, hx.1, hy.1],
   by rw [map_add, G.dup_add, hx.2, hy.2, map_add]⟩

lemma CoherentAt.smul {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x : A p} (r : R p) (hx : CoherentAt δ x) :
    CoherentAt δ (r • x) :=
  ⟨by rw [LinearMap.map_smulₛₗ, G.extract_smul, hx.1, R.extract_coact],
   by rw [LinearMap.map_smulₛₗ, G.dup_smul, hx.2, R.dup_coact, LinearMap.map_smulₛₗ]⟩

lemma isCoaction_of_coherentAt (hc : ∀ p (x : A p), CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) :=
  ⟨fun p x ↦ (hc p x).1, fun p x ↦ (hc p x).2⟩

/-- Test coaction axioms on generators. -/
lemma isCoaction_of_span (s : ∀ p, Set (A p))
    (hs : ∀ p, Submodule.span (R p) (s p) = ⊤)
    (hc : ∀ p, ∀ x ∈ s p, CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) := by
  apply isCoaction_of_coherentAt
  intro p x
  have : x ∈ Submodule.span (R p) (s p) := by rw [hs]; trivial
  induction this using Submodule.span_induction with
  | mem => exact hc p _ ‹_›
  | zero => exact coherentAt_zero δ p
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact a.smul _

lemma isCoaction_of_map_span {B : X.pt → Type*} (b : Sheets B)
    (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x))
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤) :
    G.IsCoaction (fun p ↦ δ p) :=
  isCoaction_of_span δ _ hs (by rintro p _ ⟨x, rfl⟩; exact coherentAt_of_map δ b g hg p x)

end Constructor

variable {S : RingSh X}
  {A : X.pt → Type*} {B : X.pt → Type*} {a : Sheets A} {b : Sheets B}

section

variable (M : ModSh R) (N : ModSh S) (σ : R.Hom S)
  (u : ∀ p, M p →ₛₗ[σ p] N p)

/-- Elements on which this candidate map respects coaction. -/
def mapDomain (p : X.pt) : Submodule (R p) (M p) where
  carrier := {x | N.coact p (u p x) = G.mapLinear u (M.coact p x)}
  zero_mem' := by simp
  add_mem' := by simp only [Set.mem_ofPred_eq]; intro _ _ hx hy; simp [hx, hy]
  smul_mem' := by
    have hσ (x : R p) : S.coact p (σ p x) = G.mapRingHom σ (R.coact p x) :=
      σ.good.coact p x
    simp only [Set.mem_ofPred_eq]
    intro r x hx
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ, hx, hσ]

lemma map_iff_mem_mapDomain :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ ∀ p x, x ∈ M.mapDomain N σ u p :=
  Sheets.map_iff_coact ..

lemma mem_mapDomain {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) (p : X.pt) (x : A p) :
    g p x ∈ M.mapDomain N σ u p := by
  change N.sheets.coact p _ = G.map (fun p ↦ u p) (M.sheets.coact p _)
  rw [hug.coact, hg.coact, G.map_map]

lemma map_of_span {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) :
    M.sheets.Map N.sheets (fun p ↦ u p) := by
  refine (map_iff_mem_mapDomain ..).mpr (fun p x ↦ ?_)
  suffices ⊤ ≤ M.mapDomain N σ u p from this trivial
  rw [← hs, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact M.mem_mapDomain N σ u hg hug p y

end

end ModSh

/-! ### Ring version of the constructor -/

namespace RingSh

variable {A : X.pt → Type*} [∀ p, CommRing (A p)]
  (δ : ∀ p, A p →+* G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : RingSh X :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hone : a.Global 1 :=
    (Sheets.global_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_one (δ p))
  have hmul : a.Map₂ a a (fun _ ↦ (· * ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_mul (δ p))
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_one := hone _
    good_mul := fun hx ↦ hmul hx }

end RingSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_BC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

def IsBC (u : Map φ N M) : Prop :=
  ∀ p, OAI.NumberTheory.Transcendence.IsBC (φ p) (u p)

namespace IsBC

lemma ext_hom (hu : u.IsBC) {w w' : M.Hom M'}
    (h : ∀ p x, w p (u p x) = w' p (u p x)) : w = w' :=
  Hom.ext (funext fun p ↦ (hu p).ext (h p))

/-- Universal property on the same site. -/
def lift (hu : u.IsBC) (w : Map φ N M') : M.Hom M' where
  stalk p := (hu p).lift (w p)
  good := by
    apply M.map_of_span M' (RingSh.Hom.id R) (fun p ↦ (hu p).lift (w p)) u.good
      (fun p ↦ (hu p).span_range)
    exact fun _ _ hs ↦ (w.good hs).congr (fun p _ ↦ ((hu p).lift_apply _ _).symm)

lemma lift_apply (hu : u.IsBC) (w : Map φ N M') (p : X.pt) (x : N (f p)) :
    hu.lift w p (u p x) = w p x :=
  (hu p).lift_apply _ _

/-- Base change a map `a` along `φ`.

Here `u` exhibits `M` as the pullback of `N`. In the most common use
`u'` will also exhibit `M'` as the pullback of `N'`, but this isn't
required to construct the induced hom. -/
def baseChange (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N') :
    M.Hom M' :=
  hu.lift (u'.precomp a)

lemma baseChange_apply (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N')
    (p : X.pt) (x : N (f p)) :
    hu.baseChange u' a p (u p x) = u' p (a (f p) x) :=
  hu.lift_apply _ p x

lemma baseChange_id (hu : u.IsBC) :
    hu.baseChange u (Hom.id N) = Hom.id M :=
  hu.ext_hom (hu.baseChange_apply u (Hom.id N))

lemma baseChange_comp (hu : u.IsBC) {u' : Map φ N' M'} (hu' : u'.IsBC)
    {N'' : ModSh S} {M'' : ModSh R} (u'' : Map φ N'' M'')
    (b : N'.Hom N'') (a : N.Hom N') :
    hu.baseChange u'' (b.comp a) = (hu'.baseChange u'' b).comp (hu.baseChange u' a) :=
  hu.ext_hom (by simp [baseChange_apply])

end IsBC

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

namespace Pull

variable (φ : Map f S R) (N : ModSh S) (m : ∀ p, BCModel (φ p) (N (f p)))

/-- Would-be coaction on the images of N. -/
def onGenerators (p : X.pt) :
    N (f p) →ₛₗ[(R.coact p).comp (φ p)] G (fun q ↦ (m q).carrier) p where
  toFun x := f.gOverLinear (fun q ↦ (m q).unitMap) (N.coact (f p) x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r x := by
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, RingHom.comp_apply,
      φ.coact]
    rfl

def delta (p : X.pt) : (m p).carrier →ₛₗ[R.coact p] G (fun q ↦ (m q).carrier) p :=
  (m p).isBC.liftₛₗ _ (onGenerators φ N m p)

lemma delta_unitMap (p : X.pt) (x : N (f p)) :
    delta φ N m p ((m p).unitMap x) =
      G.map (fun q ↦ (m q).unitMap) ((f.pullSheets N.sheets).coact p x) := by
  rw [delta, IsBC.liftₛₗ_apply, Geom.coact_pull]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta φ N m p) :=
  ModSh.isCoaction_of_map_span _ (f.pullSheets N.sheets) _
    (delta_unitMap φ N m) (fun p ↦ (m p).isBC.span_range)

abbrev moduleSheaf : ModSh R :=
  ModSh.ofCoact _ (coaction φ N m)

def unitMap : ModSh.Map φ N (moduleSheaf φ N m) where
  stalk p := (m p).unitMap
  good := (Sheets.map_iff_coact ..).mpr (by
    intro p x
    rw [← ModSh.coact_apply]
    unfold moduleSheaf
    rw [ModSh.coact_ofCoact]
    exact delta_unitMap φ N m p x)

lemma isBC_unitMap : (unitMap φ N m).IsBC :=
  fun p ↦ (m p).isBC

end Pull

variable (φ : Map f S R)

/-- Pullback module. -/
def pullMod (N : ModSh S) : ModSh R :=
  Pull.moduleSheaf φ N fun _ ↦ BCModel.tensor _ _

def unitMod (N : ModSh S) : ModSh.Map φ N (φ.pullMod N) :=
  Pull.unitMap φ N fun _ ↦ BCModel.tensor _ _

lemma isBC_unitMod (N : ModSh S) : (φ.unitMod N).IsBC :=
  Pull.isBC_unitMap φ N fun _ ↦ BCModel.tensor _ _

variable {N : ModSh S} {N' : ModSh S}

def pullHom (u : N.Hom N') : (φ.pullMod N).Hom (φ.pullMod N') :=
  (φ.isBC_unitMod N).baseChange (φ.unitMod N') u

lemma pullHom_id (N : ModSh S) :
    φ.pullHom (ModSh.Hom.id N) = ModSh.Hom.id _ :=
  (φ.isBC_unitMod N).baseChange_id

lemma pullHom_comp {N'' : ModSh S} (v : N'.Hom N'') (u : N.Hom N') :
    φ.pullHom (v.comp u) = (φ.pullHom v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N).baseChange_comp (φ.isBC_unitMod N') _ v u

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

lemma raw_congr {s t : X.Raw} (h : s p.support = t p.support) :
    v.raw s = v.raw t := congrArg v h

end Tangent

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

lemma derivRaw_apply (i : ι) (g : X.Raw) (x : X) :
    f.derivRaw z i g x = (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x) := rfl

lemma coordDir_raw (p : X.pt A) (i : ι) (g : X.Raw) :
    (f.coordDir z p i).raw g = p.eval (f.derivRaw z i g) := rfl

variable {f}

/-! ## Finite differences -/

open Scheme.pt

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

section fintype

variable [Fintype ι]

variable {z} {g : X.Raw} {u : ι → W.Raw}

lemma differenceAt_iff {y : W} : DifferenceAt a b y z g u ↔
    (a.rawMap g - b.rawMap g) y =
      (∑ i, (a.rawMap (z i) - b.rawMap (z i)) * u i) y := by
  simp [DifferenceAt]

lemma DifferenceAt.eventually {y : W} (h : DifferenceAt a b y z g u)
    (ha : a y = x) (hb : b y = x)
    (hz : ∀ i, X.RegAt x (z i)) (hg : X.RegAt x g) (hu : ∀ i, W.RegAt y (u i)) :
    ∀ᶠ y' in 𝓝 y, DifferenceAt a b y' z g u := by
  have reg {t} (ht : X.RegAt x t) : W.RegAt y (a.rawMap t - b.rawMap t) :=
    .sub (.map a y (ha.symm ▸ ht)) (.map b y (hb.symm ▸ ht))

  simp only [differenceAt_iff]
  refine (reg hg).eventuallyEq ?_ (differenceAt_iff.mp h)
  exact (W.regAtSubring y).sum_mem fun i _ ↦ (reg (hz i)).mul (hu i)

lemma DifferenceAt.raw_eq_sum (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (v : f.Tangent p) :
    v.raw g = ∑ i, v.raw (z i) * q.eval (u i) := by
  obtain ⟨w, hw⟩ := (bijective_prod_relD sq rfl sq.w.symm ha hb).2 (v, 0)
  obtain ⟨hwa, hwb⟩ := Prod.mk.inj hw
  have raw (t) : w.raw (a.rawMap t - b.rawMap t) = v.raw t := by
    rw [Tangent.raw_sub, ← relD_raw a (g := f) rfl ha,
      ← relD_raw b sq.w.symm hb, hwa, hwb, Tangent.zero_raw, sub_zero]
  rw [← raw, w.raw_congr (differenceAt_iff.mp h), Tangent.raw_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Tangent.raw_mul, map_sub, ← eval_pt, ← eval_pt, ha, hb, sub_self, zero_mul, zero_add,
      raw, mul_comm]

lemma DifferenceAt.eval_eq (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i : ι) :
    q.eval (u i) = p.eval (f.derivRaw z i g) := by
  classical
  rw [← coordDir_raw, h.raw_eq_sum sq ha hb]
  simp [c.coordDir_raw_coord z]

lemma DifferenceAt.diag_eq (sq : IsPullback a b f f)
    (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X)
    (h : DifferenceAt a b (d x) z g u)
    (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    d.rawMap (u i) x = f.derivRaw z i g x := by
  simpa only [eval_pt, eval_ptOs] using
    DifferenceAt.eval_eq (z := z) (g := g) (u := u) sq
      (q := d.pt (X.ptOs x)) (p := X.ptOs x)
      (by rw [← pt_comp, da, pt_id]) (by rw [← pt_comp, db, pt_id])
      (by rwa [support_pt, support_ptOs]) (by rwa [support_ptOs]) i

end fintype

lemma Chart.regAt_derivRaw [Finite ι] (c : f.Chart x (fun i ↦ z i x))
    (hz : ∀ i, X.RegAt x (z i)) {g : X.Raw} (hg : X.RegAt x g) (i : ι) :
    X.RegAt x (f.derivRaw z i g) := by
  let := Fintype.ofFinite ι
  suffices ∀ {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}, IsPullback a b f f →
      d ≫ a = 𝟙 X → d ≫ b = 𝟙 X → X.RegAt x (f.derivRaw z i g) from
    this (.of_hasPullback f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
  intro W a b d sq da db
  obtain ⟨u, hu, h⟩ := c.exists_difference z sq.w da db g
  refine ((hu i).map d x).congr ?_
  have ha : a (d x) = x := by rw [← comp_apply, da]; rfl
  have hb : b (d x) = x := by rw [← comp_apply, db]; rfl
  filter_upwards [c.eventually z hz, (d.continuous.tendsto x).eventually
    (h.eventually ha hb hz hg hu)] with y cy hy
  exact hy.diag_eq sq da db cy i

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RegularSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

section
noncomputable section

open IsLocalRing

namespace RingHom

section Cotangent

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {f : R →+* A} {ι : Type*}

lemma FormalCoord.linearIndependent_jet (x : ι → maximalIdeal A)
    (h : f.FormalCoord (fun i => (x i).val)) :
    LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨v,hv⟩ := h.surjective_evalPi (residue A) (fun j => if j = i then 1 else 0)
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e (j) : d (jet A (x j)) = if j = i then 1 else 0 := (hd _).trans (congrFun hv j)
  simpa [map_smul,e,smul_eq_mul,hi] using congrArg d hg

variable [IsNoetherianRing A]

lemma formalCoord_iff_jet (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hk : ((residue A).comp f).FormallySmooth) (x : ι → maximalIdeal A) :
    f.FormalCoord (fun i => (x i).val) ↔
      LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  refine ⟨FormalCoord.linearIndependent_jet x, fun h => ?_⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_formalCoord_ker hf ft residue_surjective
    (Ideal.fg_of_isNoetherianRing _)
  rw [ker_residue] at hm
  let y := fun i => (⟨t i,hm.ge (Ideal.subset_span ⟨i,rfl⟩)⟩ : maximalIdeal A)
  have hy := Ideal.cotangentImage_span_range y
  have hy' : Submodule.span (ResidueField A) (Set.range fun i => jet A (y i)) = ⊤ := by
    rw [← hy]
    change (Ideal.span (Set.range t)).cotangentImage = ⊤
    rw [← hm]
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨a,rfl⟩ := (maximalIdeal A).toCotangent_surjective z
    exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
  rw [formalCoord_iff_surjective_evalPi hf ft (residue A)]
  intro w
  obtain ⟨ℓ,hℓ⟩ := ((Finsupp.linearCombination _ w).comp h.repr).exists_extend
  obtain ⟨v,hv⟩ := ht.surjective_evalPi (residue A) (fun j => ℓ (jet A (y j)))
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e : d = ℓ := LinearMap.ext_on hy' (by rintro _ ⟨j,rfl⟩; exact (hd _).trans (congrFun hv j))
  subst d
  refine ⟨v,funext fun i => ?_⟩
  let z : Submodule.span (ResidueField A) (Set.range fun i => jet A (x i)) :=
    ⟨_,Submodule.subset_span ⟨i,rfl⟩⟩
  refine (hd _).symm.trans ((LinearMap.congr_fun hℓ z).trans ?_)
  rw [LinearMap.comp_apply, h.repr_eq_single i z rfl]
  simp

end Cotangent

end RingHom

namespace RingHom

section Quotient

variable {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [IsRegularLocalRing P] {f : R →+* P}

lemma FormallySmooth.quotient_regular [IsLocalRing A]
    (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    {g : P →+* A} (hs : Function.Surjective g) (hg : (g.comp f).FormallySmooth) :
    IsRegularLocalRing A ∧ f.rdim = (ker g).cotangentRank + (g.comp f).rdim := by
  have := IsLocalHom.of_surjective _ hs
  obtain ⟨t,h,he⟩ := hg.exists_formalCoord_ker hf ft hs (Ideal.fg_of_isNoetherianRing _)
  let x := fun i => (⟨t i, le_maximalIdeal (ker_ne_top g) (he.ge (Ideal.subset_span ⟨i,rfl⟩))⟩ :
    maximalIdeal P)
  have hi := h.linearIndependent_jet x
  have he' : ker g = Ideal.span (Set.range fun i => (x i).val) := he
  constructor
  · have : IsRegularLocalRing (P ⧸ ker g) := by rw [he']; exact .quotient_span x hi
    exact .of_ringEquiv (quotientKerEquivOfSurjective hs)
  · rw [he', Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hi,
      add_comm, ← Nat.card_eq_fintype_card]
    exact h.rdim_quotient ft hs he

end Quotient

section Polynomial

universe u
variable {k : Type u} [Field k] {n : ℕ}

local notation "M" => MvPolynomial (Fin n) k

open AlgebraicGeometry

lemma polynomial (p : Ideal M) [p.IsPrime] :
    let P := Localization.AtPrime p
    let f := algebraMap k P
    f.FormallySmooth ∧ f.EssFiniteType ∧
      f.rdim = ((residue P).comp f).trdegENat + (embeddingDim P : ℕ∞) := by
  intro P f
  have ec := IsScalarTower.algebraMap_eq k M P
  have hc : f.FormalChart ((algebraMap M P) ∘ MvPolynomial.X) := by
    rw [show f = _ from ec]
    exact (formalChart_X ..).postcomp (formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization p.primeCompl))
  refine ⟨hc.formallySmooth, essFiniteType_algebraMap.mpr ?_, ?_⟩
  · exact Algebra.EssFiniteType.comp k M P
  rw [hc.rdim_eq, Nat.card_fin]
  let x : Sp M := ⟨p,inferInstance⟩
  let g := Sp.map (algebraMap k M)
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr
    (finiteType_algebraMap.mpr inferInstance)
  have eh := g.height_eq_trdeg x
  have ed := g.height_add_coheight x
  let e : _ ≃+* ResidueField P := Sp.resEquiv x
  have h : (residue P).comp f = e.toRingHom.comp (g.pt ((Sp M).ptRes x)).toRingHom := by
    unfold g f
    rw [Sp.map_pt, Sp.toRingHom_pt, ec]
    ext a
    exact (Sp.resEquiv_ptRes x _).symm
  rw [h, trdegENat_comp_field, trdegENat_of_surjective
    (show Function.Surjective e.toRingHom from e.surjective), add_zero, ← eh]
  have hc' : Order.coheight x = embeddingDim P := by
    rw [← idealHeight_eq_coheight, ← WithBot.coe_eq_coe, WithBot.coe_natCast,
      ← IsRegularLocalRing.dim_eq]
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height p P).symm
  rw [← hc', ← WithBot.coe_eq_coe, ed, topologicalKrullDim_sp]
  simp

end Polynomial

section Field

variable {k A : Type*} [Field k] [CommRing A] {f : k →+* A}

lemma FormallySmooth.regular_dimension [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    IsRegularLocalRing A ∧ (f.rdim : ℕ∞) =
      ((residue A).comp f).trdegENat + embeddingDim A := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType k A := ft
  obtain ⟨n,p,hp,u,hs⟩ := Algebra.EssFiniteType.exists_local_presentation k A
  let P := Localization.AtPrime p
  let r := algebraMap k P
  let g := u.toRingHom
  have hsur : Function.Surjective g := hs
  have he : g.comp r = f := RingHom.ext (fun a => u.commutes a)
  obtain ⟨hr,hft,hd⟩ := polynomial p
  obtain ⟨reg,e⟩ := hr.quotient_regular hft hsur (by rwa [he])
  have := IsLocalHom.of_surjective g hsur
  have hek : (residue A).comp f = (ResidueField.map g).comp ((residue P).comp r) := by
    rw [← he]
    ext
    exact (ResidueField.map_residue g _).symm
  refine ⟨reg, ?_⟩
  rw [hek, trdegENat_comp_field,
    trdegENat_of_surjective (surjective_residueField_map g hsur), add_zero]
  rw [e, he, Nat.cast_add, embeddingDim_eq g hsur, Nat.cast_add, add_left_comm] at hd
  simpa using! hd

lemma FormallySmooth.isRegularLocalRing [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) : IsRegularLocalRing A :=
  (h.regular_dimension ft).1

lemma FormallySmooth.dimension_eq [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    (f.rdim : ℕ∞) = ((residue A).comp f).trdegENat + (maximalIdeal A).height :=
  have := h.isRegularLocalRing ft
  (h.regular_dimension ft).2.trans (by rw [(regular_iff A).mp ‹_›])

end Field

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

lemma height_maximalIdeal_os (x : X) :
    (maximalIdeal (X.Os x)).height = Order.coheight x := by
  rw [← WithBot.coe_eq_coe, maximalIdeal_height_eq_ringKrullDim]
  exact ringKrullDim_stalk_eq_coheight x

namespace Hom

section Relative
variable {f : X ⟶ Y}

lemma Coord.linearIndependent_jet (z : ι → maximalIdeal (X.Os x))
    (h : f.Coord x (fun i => (z i).val)) :
    LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) :=
  h.formal.linearIndependent_jet z

end Relative

section Affine

variable {f : X ⟶ Sp R}

lemma smoothAt_affine_iff :
    f.SmoothAt x ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormallySmooth := by
  rw [← coord_empty (z := Empty.elim), Sp.coord_iff, RingHom.formalCoord_empty]

lemma SmoothAt.formal_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.FormallySmooth :=
  (smoothAt_affine_iff.mp h).2

set_option backward.isDefEq.respectTransparency false in
lemma FPAt.essFiniteType_affine (h : f.FPAt x) :
    (f.pt (X.ptOs x)).toRingHom.EssFiniteType := by
  rw [Sp.toRingHom_pt_ptOs]
  refine RingHom.EssFiniteType.comp ?_ h.essFiniteType
  let p : PrimeSpectrum R := f x
  let := p.isPrime
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  have : IsLocalization p.asIdeal.primeCompl _ := Sp.isLocalization_ptOs (f x)
  exact Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl

lemma SmoothAt.rdim_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.rdim = f.rdim x := by
  obtain ⟨z,hz⟩ := h.exists_chart
  rw [(Sp.chart_iff.mp hz).2.rdim_eq, Nat.card_fin]

lemma res_comp_affine (f : X ⟶ Sp R) (x : X) :
    (IsLocalRing.residue (X.Os x)).comp (f.pt (X.ptOs x)).toRingHom =
      (f.pt (X.ptRes x)).toRingHom := by
  rw [ptRes_def, pt.pt_map, Sp.toRingHom_map]
  rfl

lemma FPAt.essFiniteType_res (h : f.FPAt x) :
    (f.pt (X.ptRes x)).toRingHom.EssFiniteType := by
  rw [← res_comp_affine]
  exact h.essFiniteType_affine.comp
    (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).essFiniteType

end Affine

section Field

variable {f : X ⟶ Sp k}

lemma SmoothAt.isRegularLocalRing (h : f.SmoothAt x) :
    IsRegularLocalRing (X.Os x) :=
  h.formal_affine.isRegularLocalRing h.fpAt.essFiniteType_affine

lemma SmoothAt.isDomain (h : f.SmoothAt x) :
    IsDomain (X.Os x) :=
  have := h.isRegularLocalRing
  IsRegularLocalRing.isDomain _

lemma SmoothAt.coord_iff_jet [PerfectField k] (h : f.SmoothAt x)
    (z : ι → maximalIdeal (X.Os x)) :
    f.Coord x (fun i => (z i).val) ↔
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) := by
  have := h.isRegularLocalRing
  rw [Sp.coord_iff, and_iff_right h.fpAt, RingHom.formalCoord_iff_jet h.formal_affine
      h.fpAt.essFiniteType_affine]
  rw [res_comp_affine]
  exact .of_perfectField h.fpAt.essFiniteType_res

lemma SmoothAt.rdim_eq_resTrdeg_add_coheight (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = f.resTrdeg x + Order.coheight x := by
  have h' := h.formal_affine.dimension_eq h.fpAt.essFiniteType_affine
  rwa [h.rdim_affine, height_maximalIdeal_os, res_comp_affine] at h'

variable [LocallyOfFiniteType f]

lemma SmoothAt.rdim_eq (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = Order.height x + Order.coheight x := by
  rw [f.height_eq_resTrdeg]
  exact h.rdim_eq_resTrdeg_add_coheight

lemma SmoothAt.rdim_eq_of_irreducible [IrreducibleSpace X] (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X := by
  rw [← WithBot.coe_natCast,h.rdim_eq]
  exact f.height_add_coheight_of_irreducible x

end Field

end Hom

section Components

open TopologicalSpace Topology

/-- Domain stalk gives a unique largest generization. -/
lemma exists_top_ge (x : X) [IsDomain (X.Os x)] :
    ∃ η : X, x ≤ η ∧ ∀ y, x ≤ y → y ≤ η := by
  let i : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hr (y : X) : y ∈ Set.range i ↔ x ≤ y := Set.ext_iff.mp range_fromSpecStalk y
  refine ⟨i ⊤,(hr _).mp (Set.mem_range_self _),fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (hr y).mpr hy
  exact (show (⊤ : Sp _) ⤳ z from (show z ≤ ⊤ from le_top)).map i.continuous

lemma le_max_of_ge [IsDomain (X.Os x)]
    {y η : X} (hy : x ≤ y) (hη : x ≤ η) (hm : IsMax η) : y ≤ η := by
  obtain ⟨_,_,htop⟩ := exists_top_ge x
  exact (htop y hy).trans (hm (htop η hη))

variable [IsLocallyNoetherian X]

lemma mem_interior_component [IsDomain (X.Os x)] {s : Set X}
    (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    x ∈ interior s := by
  obtain ⟨η,hη,rfl⟩ := component_iff.mp hs
  exact (mem_interior_closed_iff isClosed_closure).mpr fun y hy =>
    specializes_iff_mem_closure.mp (le_max_of_ge hy (specializes_iff_mem_closure.mpr hx) hη)

lemma isClopen_component (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) : IsClopen s := by
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_interior_iff_mem_nhds.mp (mem_interior_component hs hx)
  exact ⟨isClosed_of_mem_irreducibleComponents _ hs, ho⟩

lemma connectedComponent_eq (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    _root_.connectedComponent x = s :=
  ((isClopen_component h hs).connectedComponent_subset hx).antisymm
    (hs.1.2.isPreconnected.subset_connectedComponent hx)

lemma isIntegral_of_domain [ConnectedSpace X] (h : ∀ x, IsDomain (X.Os x)) :
    IsIntegral X := by
  have : IrreducibleSpace X := by
    let x : X := Classical.ofNonempty
    have he := (isClopen_component h (irreducibleComponent_mem_irreducibleComponents x)).eq_univ
      isIrreducible_irreducibleComponent.1
    apply (irreducibleSpace_def _).mpr
    show IsIrreducible Set.univ
    rw [← he]
    exact isIrreducible_irreducibleComponent
  have : IsReduced X := @isReduced_of_isReduced_stalk X fun x =>
    inferInstanceAs (_root_.IsReduced (X.Os x))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Components

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isRegularLocalRing (x : X) : IsRegularLocalRing (X.Os x) :=
  (f.smoothAt x).isRegularLocalRing

lemma isDomain_os (x : X) : IsDomain (X.Os x) :=
  (f.smoothAt x).isDomain

lemma isIntegral_of_smooth [ConnectedSpace X] : IsIntegral X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_domain f.isDomain_os

lemma isClopen_component_of_smooth {s : Set X} (hs : s ∈ irreducibleComponents X) :
    IsClopen s :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isClopen_component f.isDomain_os hs

lemma rdim_eq_dim [PreconnectedSpace X] (x : X) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X :=
  have : ConnectedSpace X := ⟨⟨x⟩⟩
  have := f.isIntegral_of_smooth
  (f.smoothAt x).rdim_eq_of_irreducible

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_SNCExponent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exponents of monomials in SNC divisors -/

section

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
variable {ι : Type*} {D : ι → X.IdealSheafData} {a : ι → X.Os x}

lemma SNCAt.generator_regular (h : f.SNCAt x D) (i : ι) {b : X.Os x}
    (hb : (D i).stalk x = Ideal.span {b}) : b ∈ (X.Os x)⁰ :=
  (h.principal i).of_le_span hb.le

/-- A product of powers in other labels doesn't vanish on a given label. -/
lemma SNCAt.monomial_stratum (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n : ι → ℕ)
    {i : ι} (hi : x ∈ (D i).support) {s : Finset ι} (hs : i ∉ s) :
    (∏ j ∈ s, a j ^ n j) ∉ (D i).stalk x := by
  obtain ⟨y, rfl⟩ := (D i).range_subschemeι.ge hi
  rw [← ker_mapOs_subschemeι, RingHom.mem_ker, map_prod]
  refine nonZeroDivisors.ne_zero (prod_mem fun j hj => ?_)
  rw [map_pow]
  have h' := h.stratum_range
    (e := fun _ : Unit => i) (m := fun _ : Unit => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun _ _ e => hs (e ▸ hj)) (by simp [ker_subschemeι])
  exact pow_mem (h'.generator_regular () (by
    rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton])) _

/-- Monomial divisibility is measured by exponents at all active labels. -/
lemma SNCAt.monomial_dvd [Fintype ι] (h : f.SNCAt x D)
    (ha : ∀ i, (D i).stalk x = Ideal.span {a i}) (n m : ι → ℕ) :
    (∏ i, a i ^ n i) ∣ (∏ i, a i ^ m i) ↔ ∀ i, x ∈ (D i).support → n i ≤ m i := by
  classical
  refine ⟨fun hd i hi => ?_, fun hm => Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)⟩
  · by_contra! hlt
    have hb : a i ^ (m i + 1) ∣ (∏ i, a i ^ m i) :=
      (pow_dvd_pow (a i) hlt).trans ((Finset.dvd_prod_of_mem (fun j => a j ^ n j)
        (Finset.mem_univ i)).trans hd)
    obtain ⟨c, hc⟩ := hb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pow_succ, mul_assoc] at hc
    rw [mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (h.generator_regular i (ha i)) _)] at hc
    apply h.monomial_stratum ha m hi (Finset.notMem_erase _ _)
    rw [hc, ha]
    exact Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩
  · by_cases hi : x ∈ (D i).support
    · exact pow_dvd_pow _ (hm i hi)
    · rw [mem_support_iff_stalk_ne_top, ha, not_ne_iff, Ideal.span_singleton_eq_top] at hi
      exact (hi.pow _).dvd

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Split
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting SNC labels

A label can be split into disjoint pieces without changing the SNC
property. Over a field, we can split into irreducible labels (assuming
quasi-compact to ensure finiteness). We can also compute equations of
all Cartier divisors supported in the union as monomials in the labels.
-/

section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme
open IdealSheafData

universe u
variable {X Y : Scheme.{u}}
variable {ι κ μ : Type*}

namespace IdealSheafData

/-- Split labels `D i` into disjoint pieces `E j`. -/
structure Splitting (D : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) (p : κ → ι) : Prop where
  mem_iff (i) (x : X) : x ∈ (D i).support ↔ ∃ j, p j = i ∧ x ∈ (E j).support
  unique {j j' x} : p j = p j' → x ∈ (E j).support → x ∈ (E j').support → j = j'
  stalk {j x} : x ∈ (E j).support → (E j).stalk x = (D (p j)).stalk x

namespace Splitting

variable {D : ι → X.IdealSheafData} {E : κ → X.IdealSheafData} {p : κ → ι}

lemma sum_right (h : Splitting D E p) (H : μ → X.IdealSheafData) :
    Splitting (Sum.elim H D) (Sum.elim H E) (Sum.map id p) where
  mem_iff i x := by cases i <;> simp [h.mem_iff]
  unique {j j' x} := by
    cases j <;> cases j' <;> simp
    · exact fun h _ _ => h
    · exact h.unique
  stalk {j x} := by cases j <;> simp; exact h.stalk

lemma forall_notMem (h : Splitting D E p) (x : X) :
    (∀ i, x ∉ (D i).support) ↔ ∀ j, x ∉ (E j).support :=
  ⟨fun g j hx => g _ ((h.mem_iff _ x).mpr ⟨j,rfl,hx⟩), fun g i hx => by
    obtain ⟨j,-,hj⟩ := (h.mem_iff _ x).mp hx
    exact g j hj⟩

lemma prod (h : Splitting D E p) (i : ι) (s : Finset κ)
    (hs : ∀ j, j ∈ s ↔ p j = i) :
    D i = ∏ j ∈ s, E j := by
  refine ext_stalk fun x => ?_
  by_cases hx : x ∈ (D i).support
  · obtain ⟨j,rfl,hj⟩ := (h.mem_iff _ x).mp hx
    rw [stalk_prod,Finset.prod_eq_single_of_mem j ((hs _).mpr rfl),h.stalk hj]
    intro k hk ne
    rw [Ideal.one_eq_top]
    exact not_ne_iff.mp (fun e => ne (h.unique ((hs _).mp hk)
      ((mem_support_iff_stalk_ne_top _).mpr e) hj))
  · have hy : x ∉ (∏ j ∈ s, E j).support := by
      simpa [mem_support_prod,hs,h.mem_iff] using hx
    simp [mem_support_iff_stalk_ne_top] at hx hy
    rw [stalk_prod]
    exact hx.trans hy.symm

open Filter Topology

lemma eventually_stalk [Finite κ] (h : Splitting D E p) {j : κ} {x : X}
    (hx : x ∈ (E j).support) :
    ∀ᶠ y in 𝓝 x, (E j).stalk y = (D (p j)).stalk y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ (E k).support → x ∈ (E k).support := by
    rw [eventually_all]
    intro k
    by_cases hk : x ∈ (E k).support
    · exact .of_forall (fun _ _ => hk)
    · filter_upwards [(E k).support.isClosed.isOpen_compl.mem_nhds hk] with y hy
      exact fun g => False.elim (hy g)
  filter_upwards [hev] with y hy
  by_cases he : y ∈ (E j).support
  · exact h.stalk he
  · have hd : y ∉ (D (p j)).support := by
      rw [h.mem_iff]
      rintro ⟨k,hk,g⟩
      exact he (h.unique hk (hy k g) hx ▸ g)
    simp [mem_support_iff_stalk_ne_top] at he hd
    exact he.trans hd.symm

lemma sncAt_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} {x : X} :
    f.SNCAt x D ↔ f.SNCAt x E := by
  constructor
  · intro hd
    exact hd.of_eventually_eq (e := fun j => p j)
      (fun j j' he => Subtype.ext (h.unique he j.property j'.property))
      (fun j => h.eventually_stalk j.property)
  · intro he
    choose q hq hm using fun i : Hom.active x D => (h.mem_iff _ _).mp i.property
    exact he.of_eventually_eq (e := q)
      (fun i i' e => Subtype.ext (by rw [← hq i, ← hq i', e]))
      (fun i => (h.eventually_stalk (hm i)).mono (by rw [hq i]; exact fun _ => Eq.symm))

lemma snc_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} :
    f.SNC D ↔ f.SNC E := by
  simp only [Hom.snc_iff,h.sncAt_iff]

lemma reindex (h : Splitting D E p) (e : μ ≃ κ) : Splitting D (E ∘ e) (p ∘ e) where
  mem_iff i x := (h.mem_iff i x).trans (e.exists_congr_right.symm)
  unique he hx hy := e.injective (h.unique he hx hy)
  stalk hx := h.stalk hx

end Splitting

lemma exists_open_piece (I : X.IdealSheafData) (U : I.subscheme.Opens)
    (hu : IsClosed (U : Set I.subscheme)) :
    ∃ J : X.IdealSheafData, (J.support : Set X) = I.subschemeι '' U ∧
      ∀ x ∈ J.support, J.stalk x = I.stalk x := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by rwa [U.range_ι])
  let i := U.ι ≫ I.subschemeι
  refine ⟨i.ker, ?_, ?_⟩
  · rw [Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
    change Set.range (I.subschemeι ∘ U.ι) = _
    rw [Set.range_comp,U.range_ι]
  · intro x hx
    obtain ⟨y,rfl⟩ := (i.mem_support_ker _).mp hx
    have e : I.stalk (i y) = RingHom.ker (I.subschemeι.mapOs (U.ι y)) := by
      simpa using! I.subschemeι.stalk_ker (U.ι y)
    rw [Hom.stalk_ker,e]
    unfold i
    rw [Hom.comp_mapOs]
    exact RingHom.ker_comp_of_injective _ (U.ι.bijective_mapOs_flat y).injective

lemma exists_splitting [Finite ι] [IsNoetherian X] (D : ι → X.IdealSheafData)
    (hd : ∀ i z, IsDomain ((D i).subscheme.Os z)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι), Splitting D E p ∧
      ∀ j, IsIrreducible ((E j).support : Set X) := by
  have (i : ι) : IsNoetherian (D i).subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian (D i).subschemeι
    have : CompactSpace (D i).subscheme :=
      (D i).subschemeι.isClosedEmbedding.compactSpace
    exact {}
  have (i : ι) : Finite (irreducibleComponents (D i).subscheme) :=
    NoetherianSpace.finite_irreducibleComponents
  choose J hJ hs using fun (i : ι) (z : irreducibleComponents (D i).subscheme) =>
    exists_open_piece (D i) ⟨z.val,(isClopen_component (hd i) z.property).isOpen⟩
      (isClopen_component (hd i) z.property).isClosed
  let A := Σ i : ι, irreducibleComponents (D i).subscheme
  let E : A → X.IdealSheafData := fun a => J a.1 a.2
  have hr (i z) : ((J i z).support : Set X) = (D i).subschemeι '' z.val := hJ i z
  have split : Splitting D E Sigma.fst := by
    refine ⟨?_,?_,fun hx => hs _ _ _ hx⟩
    · intro i x
      constructor
      · intro hx
        obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
        exact ⟨⟨i,⟨_,irreducibleComponent_mem_irreducibleComponents y⟩⟩,rfl,
          (hr i _).ge ⟨y,mem_irreducibleComponent,rfl⟩⟩
      · rintro ⟨⟨_,z⟩,rfl,hx⟩
        obtain ⟨y,-,rfl⟩ := (hr _ z).le hx
        exact range_subschemeι _ |>.le (Set.mem_range_self _)
    · rintro ⟨i,z⟩ ⟨i',z'⟩ x (h : i = i') hx hx'
      subst i'
      obtain ⟨y,hy,rfl⟩ := (hr i z).le hx
      obtain ⟨y',hy',he⟩ := (hr i z').le hx'
      obtain rfl := (D i).subschemeι.isEmbedding.injective he
      have : z = z' := Subtype.ext
        ((connectedComponent_eq (hd i) z.property hy).symm.trans
          (connectedComponent_eq (hd i) z'.property hy'))
      subst z'
      rfl
  let e := (Finite.equivFin A).symm
  refine ⟨_,_,_,split.reindex e,fun j => ?_⟩
  change IsIrreducible ((J _ (e j).2).support : Set X)
  rw [hr]
  exact (e j).2.property.1.image _ (Hom.continuous _).continuousOn

end IdealSheafData

namespace Hom.SNC

lemma smooth_label {f : X ⟶ Y} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (i : ι) : Smooth ((D i).subschemeι ≫ f) :=
  (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1

variable {k : Type u} [Field k] {f : X ⟶ Sp k} {D : ι → X.IdealSheafData}

lemma split [CompactSpace X] (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have := h.finite
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨n,E,p,g,r⟩ := exists_splitting D (fun i =>
    have := h.smooth_label i
    ((D i).subschemeι ≫ f).isDomain_os)
  exact ⟨n,E,p,g.snc_iff.mp h,r,g⟩

lemma split_right [CompactSpace X] {H : κ → X.IdealSheafData}
    (h : f.SNC (Sum.elim H D)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC (Sum.elim H E) ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have hd : f.SNC D := h.restrict Sum.inr_injective
  have := hd.finite
  have := (h.restrict Sum.inl_injective).finite
  obtain ⟨n,E,p,-,r,g⟩ := hd.split
  exact ⟨n,E,p,(g.sum_right H).snc_iff.mp h,r,g⟩

end Hom.SNC

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_AbArrow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

@[implicit_reducible]
def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

@[implicit_reducible]
def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

end Arrow

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

@[implicit_reducible]
def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

@[implicit_reducible]
def CxSh.Arrow.term {A : CxSh T} {B : CxSh S} (u : A.Arrow B) (i : ℤ) :
    (A.term i).Arrow (B.term i) :=
  ⟨u.base, fun p => (u.app p).f i, u.map i⟩

namespace AbSh

/-! ## Discontinuous cochains -/

@[implicit_reducible]
def sky (A : AbSh S) : AbSh S where
  stalk p := .of (G (fun q => A.stalk q) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fun q => A.stalk q)))

abbrev D0 (A : AbSh S) := ∀ p, A.stalk p

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def d0 (f : A.Hom B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x p)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

end Hom

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

@[implicit_reducible]
def sky (f : A.Arrow B) : A.sky.Arrow B.sky :=
  ⟨f.base, fun _ => f.base.gOverAddHom f.app, f.base.sheets_gOver _⟩

def d0 (f : A.Arrow B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x (f.base p))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

@[simp] lemma arrow_d0 (f : A.Hom B) : f.arrow.d0 = f.d0 := rfl

end Hom

namespace Hom
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

/-! ### Additivity and exactness -/

@[simp] lemma zero_d0 : (0 : A.Hom B).d0 = 0 := rfl

@[simp] lemma add_d0 (f g : A.Hom B) : (f+g).d0 = f.d0 + g.d0 := rfl

/-! ### Low connecting homomorphism, differential with positive sign -/

end Hom

/-! ## Subgroups and kernels -/

abbrev Subgroups (A : AbSh S) := ∀ p, AddSubgroup (A.stalk p)
abbrev IsOpenSub (A : AbSh S) (P : A.Subgroups) := A.sheets.Open (fun p x => x ∈ P p)

@[implicit_reducible]
def sub (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) : AbSh S where
  stalk p := .of (P p)
  sheets := h.sub
  additive := {
    zero := A.additive.zero
    add := fun _ _ _ hs ht => A.additive.add hs ht
    neg := fun _ _ hs => A.additive.neg hs
  }

def subtype (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    (A.sub P h).Hom A :=
  ⟨fun p => (P p).subtype, h.map_val⟩

namespace Arrow

variable {A : AbSh T} {B : AbSh S}

@[implicit_reducible]
def liftSub (f : A.Arrow B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Arrow (B.sub Q h) :=
  ⟨f.base, fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

@[implicit_reducible]
def restrict (f : A.Arrow B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.sub P h).Arrow (B.sub Q k) where
  base := f.base
  app p := ((f.app p).comp (P _).subtype).codRestrict (Q p) (fun x => hf p _ x.2)
  map := f.map.comp (f.base.pull_map (A.subtype P h).map)

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S}

lemma kernel_open (f : A.Hom B) :
    A.IsOpenSub (fun p => (f.app p).ker) :=
  f.map.open_equal (0 : A.Hom B).map

@[implicit_reducible]
def kernel (f : A.Hom B) : AbSh S :=
  A.sub _ f.kernel_open

end Hom
end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_GIter
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the Godement comonad

Here and in Godement resolutions we index **starting at zero**:
`GIter A 0` is `G A`.

We expose basic operations on `GIter` for extending structures
(definitionally landing in the corresponding ones on `G` at zero
or successor). Moreover operations like (-), (+), (•) are implemented
via these primitives, for good defeq even with the iteration count
a variable.

As `G` preserves finite products, to check laws one can represent any
finite number of inputs as projections from a *single* element
(`inductionOn₂` etc.) and then combine using `map₂_map`. Or induct
on the iteration count, reducing to facts already known about `G`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable {S : Site.{u}}

/-- Iterated G. -/
@[implicit_reducible]
def GIter (A : S.pt → Type v) : ℕ → S.pt → Type (max u v) :=
  Nat.rec (motive := fun _ => S.pt → Type (max u v)) (G A) (fun _ X => G X)

namespace GIter

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {X : S.pt → Type*} {p : S.pt}

@[implicit_reducible]
def map (n : ℕ) (f : ∀ p, A p → B p) : GIter A n p → GIter B n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p)
    (fun _ => G.map f) (fun _ m _ => G.map m) n p

@[implicit_reducible]
def map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    GIter A n p → GIter B n p → GIter C n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p → GIter C k p)
    (fun _ => G.map₂ h) (fun _ m _ => G.map₂ m) n p

@[implicit_reducible]
def global (n : ℕ) (x : ∀ p, A p) : ∀ p, GIter A n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p)
    (G.global x) (fun _ m => G.global m) n

lemma map_zero_iter (f : ∀ p, A p → B p) :
    map (p := p) 0 f = G.map f := rfl

lemma map_succ (n : ℕ) (f : ∀ p, A p → B p) :
    map (p := p) (n+1) f = G.map (fun _ => map n f) := rfl

lemma map₂_zero_iter (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) 0 h = G.map₂ h := rfl

lemma map₂_succ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) (n+1) h = G.map₂ (fun _ => map₂ n h) := rfl

lemma global_zero_iter (x : ∀ p, A p) : global 0 x = G.global x := rfl

lemma global_succ (n : ℕ) (x : ∀ p, A p) :
    global (n+1) x = G.global (global n x) := rfl

variable {n : ℕ}

lemma map_id (y : GIter A n p) : map n (fun _ x => x) y = y := by
  induction n generalizing p with
  | zero => exact G.map_id y
  | succ n ih =>
    rw [map_succ]
    simp_rw [show (fun _ => map n (fun _ x => x)) = fun (q : S.pt) (x : GIter A n q) => x from
      funext fun _ => funext ih]
    exact G.map_id _

lemma map_map (g : ∀ p, B p → C p) (f : ∀ p, A p → B p) (y : GIter A n p) :
    map n g (map n f y) = map n (fun q x => g q (f q x)) y := by
  induction n generalizing p with
  | zero => exact G.map_map g f y
  | succ n ih => simp only [map_succ, G.map_map, ih]

lemma map_const (b : ∀ q, B q) (y : GIter A n p) :
    map n (fun q _ => b q) y = global n b p := by
  induction n generalizing p with
  | zero =>
    change G A p at y
    induction y using G.inductionOn
    rw [map_zero_iter, G.map_germ, global_zero_iter]
    exact (G.global_eq_germ b _).symm
  | succ n ih =>
    change G (GIter A n) p at y
    induction y using G.inductionOn
    simp only [map_succ, G.map_germ, ih, global_succ]
    exact (G.global_eq_germ _ _).symm

lemma map₂_map (h : ∀ p, A p → B p → C p)
    (f : ∀ p, X p → A p) (g : ∀ p, X p → B p) (z : GIter X n p) :
    map₂ n h (map n f z) (map n g z) =
    map n (fun q x => h q (f q x) (g q x)) z := by
  induction n generalizing p with
  | zero =>
    change G X p at z
    induction z using G.inductionOn
    simp only [map_zero_iter, map₂_zero_iter, G.map_germ, G.map₂_germ]
  | succ n ih =>
    change G (GIter X n) p at z
    induction z using G.inductionOn
    simp only [map_succ, map₂_succ, G.map_germ, G.map₂_germ, ih]

lemma pair_proj (a : GIter A n p) (b : GIter B n p) :
    map n (fun _ => Prod.fst) (map₂ n (fun _ => Prod.mk) a b) = a ∧
    map n (fun _ => Prod.snd) (map₂ n (fun _ => Prod.mk) a b) = b := by
  induction n generalizing p with
  | zero =>
    change G A p at a
    change G B p at b
    induction a,b using G.inductionOn₂
    simp [map_zero_iter, map₂_zero_iter]
  | succ n ih =>
    change G (GIter A n) p at a
    change G (GIter B n) p at b
    induction a,b using G.inductionOn₂
    simp [map_succ, map₂_succ, ih]

@[elab_as_elim] lemma inductionOn {P : GIter A n p → Prop}
    (a : GIter A n p) (h : ∀ f (z : GIter A n p), P (map n f z)) : P a := by
  rw [← map_id a]; apply h

@[elab_as_elim] lemma inductionOn₂ {P : GIter A n p → GIter B n p → Prop}
    (a : GIter A n p) (b : GIter B n p)
    (h : ∀ f g (z : GIter (fun p => A p × B p) n p), P (map n f z) (map n g z)) :
    P a b := by
  nth_rw 1 [← (pair_proj a b).1]
  nth_rw 2 [← (pair_proj a b).2]
  apply h

@[elab_as_elim] lemma inductionOn₃ {P : GIter A n p → GIter B n p → GIter C n p → Prop}
    (a : GIter A n p) (b : GIter B n p) (c : GIter C n p)
    (h : ∀ f g k (z : GIter (fun p => A p × B p × C p) n p),
      P (map n f z) (map n g z) (map n k z)) :
    P a b c := by
  induction b,c using inductionOn₂ with | _ f g z =>
  induction a,z using inductionOn₂
  rw [map_map, map_map]
  apply h

/-! ## Groups and scalars -/

section

variable [∀ q, AddCommGroup (A q)]

instance instZero : Zero (GIter A n p) := ⟨global n (fun _ => 0) p⟩
instance instAdd : Add (GIter A n p) := ⟨map₂ n (fun _ => (· + ·))⟩
instance instNeg : Neg (GIter A n p) := ⟨map n (fun _ => (- ·))⟩
instance instSub : Sub (GIter A n p) := ⟨map₂ n (fun _ => (· - ·))⟩
instance instNSMul : NSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩
instance instZSMul : ZSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩

section
variable (f g : ∀ p, X p → A p) (z : GIter X n p)

lemma zero_map : map n (fun _ _ => 0) z = (0 : GIter A n p) := map_const _ _

lemma add_map : map n f z + map n g z = map n (fun q x => f q x + g q x) z :=
  map₂_map (fun _ => (· + ·)) f g z

lemma sub_map : map n f z - map n g z = map n (fun q x => f q x - g q x) z :=
  map₂_map (fun _ => (· - ·)) f g z

lemma neg_map : -map n f z = map n (fun q x => -f q x) z :=
  map_map (fun _ => (- ·)) f z

lemma nsmul_map (r : ℕ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

lemma zsmul_map (r : ℤ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

end

instance instAddCommGroup : AddCommGroup (GIter A n p) where
  add_assoc a b c := by induction a,b,c using inductionOn₃; simp [add_map, add_assoc]
  zero_add a := by
    induction a using inductionOn with | _ f z =>
    rw [← zero_map z, add_map]; simp
  add_zero a := by
    induction a using inductionOn with | _ f z =>
    rw [← zero_map z, add_map]; simp
  add_comm a b := by
    induction a,b using inductionOn₂
    simp only [add_map]; congr 1; funext; apply add_comm
  neg_add_cancel a := by induction a using inductionOn; simp [neg_map, add_map, zero_map]
  sub_eq_add_neg a b := by
    induction a,b using inductionOn₂
    rw [sub_map, neg_map, add_map]; simp [sub_eq_add_neg]
  nsmul_zero a := by induction a using inductionOn; simp [nsmul_map, zero_map]
  nsmul_succ r a := by induction a using inductionOn; simp [nsmul_map, add_map, succ_nsmul]
  zsmul_zero' a := by induction a using inductionOn; simp [zsmul_map, zero_map]
  zsmul_succ' r a := by
    induction a using inductionOn; simp only [zsmul_map, add_map]
    congr 1; funext; apply SubNegMonoid.zsmul_succ'
  zsmul_neg' r a := by
    induction a using inductionOn; simp only [zsmul_map, neg_map]
    congr 1; funext; apply SubNegMonoid.zsmul_neg'

end

section

variable (K : Type*) [Ring K] [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]

@[implicit_reducible] def constSMul : SMul K (GIter A n p) :=
  ⟨fun r => map n (fun _ => (r • ·))⟩

attribute [local instance] constSMul

lemma scalar_map (r : K) (f : ∀ p, X p → A p) (z : GIter X n p) :
    r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

@[implicit_reducible]
def constModule : Module K (GIter A n p) where
  one_smul a := by induction a using inductionOn; simp [scalar_map]
  mul_smul r s a := by induction a using inductionOn; simp [scalar_map, mul_smul]
  smul_zero r := by
    let z : GIter A n p := 0
    rw [← zero_map z, scalar_map]; simp
  smul_add r a b := by induction a,b using inductionOn₂; simp [add_map, scalar_map, smul_add]
  add_smul r s a := by induction a using inductionOn; simp [add_map, scalar_map, add_smul]
  zero_smul a := by induction a using inductionOn; simp [scalar_map, zero_map]

end

@[implicit_reducible]
def mapAddHom [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
    (n : ℕ) (f : ∀ q, A q →+ B q) : GIter A n p →+ GIter B n p where
  toFun := map n (fun q => f q)
  map_zero' := by
    rw [← zero_map (0 : GIter A n p), map_map]
    simp [zero_map]
  map_add' a b := by induction a,b using inductionOn₂; simp [add_map, map_map]

/-! ## Associated sheaf -/

@[implicit_reducible]
def sheets (A : S.pt → Type*) (n : ℕ) : Sheets (GIter A n) :=
  Nat.casesOn n (motive := fun n => Sheets (GIter A n))
    (G.sheets A) (fun n => G.sheets (GIter A n))

lemma sheets_map (n : ℕ) (f : ∀ p, A p → B p) :
    (sheets A n).Map (sheets B n) (fun _ => map n f) := by
  cases n with
  | zero => exact G.sheets_map f
  | succ n => exact G.sheets_map (fun _ => map n f)

lemma sheets_map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    (sheets A n).Map₂ (sheets B n) (sheets C n) (fun _ => map₂ n h) := by
  cases n with
  | zero => exact G.sheets_map₂ h
  | succ n => exact G.sheets_map₂ (fun _ => map₂ n h)

lemma sheets_global (n : ℕ) (x : ∀ p, A p) :
    (sheets A n).Global (global n x) := by
  cases n with
  | zero => exact G.sheets_global x
  | succ n => exact G.sheets_global (global n x)

instance instAdditiveSheets [∀ q, AddCommGroup (A q)] : (sheets A n).Additive where
  zero := sheets_global n _
  add := sheets_map₂ n (fun _ => (· + ·))
  neg := sheets_map n (fun _ => (- ·))

end GIter
end OAI.NumberTheory.Transcendence.Site

namespace OAI.NumberTheory.Transcendence.Geom

open Site
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {X : S.pt → Type*} {Y : S.pt → Type*} {Z : S.pt → Type*}
variable {p : S.pt}

variable (f : Geom S T)

@[implicit_reducible]
def it (n : ℕ) (m : ∀ p, A (f p) → X p) : GIter A n (f p) → GIter X n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k (f p) → GIter X k p)
    (fun _ => f.gOver m) (fun _ h _ => f.gOver h) n p

lemma sheets_it (n : ℕ) (m : ∀ p, A (f p) → X p) :
    (f.pullSheets (GIter.sheets A n)).Map (GIter.sheets X n) (fun _ => f.it n m) := by
  cases n with
  | zero => exact f.sheets_gOver m
  | succ n => exact f.sheets_gOver (fun _ => f.it n m)

variable {n : ℕ}

lemma it_succ (m : ∀ p, A (f p) → X p) :
    f.it (p := p) (n+1) m = f.gOver (fun _ => f.it n m) := rfl

lemma it_map (m : ∀ p, B (f p) → X p) (k : ∀ q, A q → B q)
    (a : GIter A n (f p)) :
    f.it n m (GIter.map n k a) = f.it n (fun q x => m q (k (f q) x)) a := by
  induction n generalizing p with
  | zero => exact f.gOver_map m k a
  | succ n ih =>
    rw [it_succ, GIter.map_succ, it_succ, gOver_map]
    simp only [ih]

lemma map_it (m : ∀ p, A (f p) → X p) (k : ∀ p, X p → Y p) (a : GIter A n (f p)) :
    GIter.map n k (f.it n m a) = f.it n (fun q x => k q (m q x)) a := by
  induction n generalizing p with
  | zero => exact f.map_gOver m k a
  | succ n ih =>
    rw [GIter.map_succ, it_succ, it_succ, map_gOver]
    simp only [ih]

lemma it_map₂ (m : ∀ p, A (f p) → X p) (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : GIter A n (f p)) (b : GIter B n (f p)) :
    f.it n v (GIter.map₂ n h a b) =
      GIter.map₂ n k (f.it n m a) (f.it n u b) := by
  induction n generalizing p with
  | zero => exact f.gOver_map₂ m u v h k e a b
  | succ n ih =>
    exact f.gOver_map₂ (fun _ => f.it n m) (fun _ => f.it n u) (fun _ => f.it n v)
      (fun _ => GIter.map₂ n h) (fun _ => GIter.map₂ n k) (fun _ => ih) a b

lemma it_global (m : ∀ p, A (f p) → X p) (x : ∀ q, A q) :
    f.it n m (GIter.global n x (f p)) =
      GIter.global n (fun p => m p (x (f p))) p := by
  induction n generalizing p with
  | zero => exact f.gOver_global m x
  | succ n ih => simp [it_succ, GIter.global_succ, ih]

@[implicit_reducible]
def itAddHom [∀ q, AddCommGroup (A q)] [∀ p, AddCommGroup (X p)]
    (n : ℕ) (m : ∀ p, A (f p) →+ X p) :
    GIter A n (f p) →+ GIter X n p where
  toFun := f.it n (fun p => m p)
  map_zero' := by
    change f.it n _ (GIter.global n (fun _ => 0) _) = _
    rw [it_global]
    simp only [map_zero]
    rfl
  map_add' := f.it_map₂ _ _ _ (fun _ => (· + ·)) (fun _ => (· + ·)) (fun _ => map_add _)

end OAI.NumberTheory.Transcendence.Geom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Step
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_succ _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated skies

For `A : CxSh S`, write `A.step n` for the (n+1)-fold iterate of the
skyscraper monad (`A.sky` at n=0).

More generally applied to a family `X` of stalk complexes it's called
`CxSh.stage X n`. The first one is `coind X` (coinduction). This file
also gives cofaces.

Note: as elsewhere constant-ring scalar instances (`Scalar`) are
intended for ordinary rings like the base field. If using types of germs,
sections etc. as scalars, be careful not to confuse with the pointwise
action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

open Site (G GIter)

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

variable {A : CxSh S}
variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

@[implicit_reducible]
def stage (X : S.pt → Cx) (n : ℕ) : CxSh S where
  stalk p := {
    E i := AddCommGrpCat.of (GIter (fun q => (X q).E i) n p)
    d h := GIter.mapAddHom n (fun q => (X q).d h)
    d_d h h' z := by
      change GIter.map n _ (GIter.map n _ z) = _
      rw [GIter.map_map]
      simp only [Cx.d_d]
      exact GIter.zero_map _ }
  sheets i := GIter.sheets _ n
  additive _ := by change (GIter.sheets _ n).Additive; infer_instance
  d_map h := GIter.sheets_map n (fun q => (X q).d h)

instance instScalarStageOfScalar (n : ℕ) [∀ p, (X p).Scalar K] : (stage X n).Scalar K where
  scalar p := {
    inst i := GIter.constModule (A := fun q => (X q).E i) K
    d_smul h r z := by
      change GIter.map n _ (GIter.map n (fun _ => (r • ·)) z) =
        GIter.map n (fun _ => (r • ·)) (GIter.map n (fun q => (X q).d h) z)
      rw [GIter.map_map, GIter.map_map]
      simp }
  map i r := GIter.sheets_map n (fun _ x => r • x)

/-- Iterating the stalk-skyscraper monad n+1 times. -/
abbrev step (A : CxSh S) := stage A.stalk

@[implicit_reducible]
def stageMap (n : ℕ) (m : ∀ p, X p ⟶ₖ Y p) : (stage X n).Hom (stage Y n) where
  app _ := {
    f i := GIter.mapAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (GIter.map n (fun p => (m p).f i) x) =
        GIter.map n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [GIter.map_map, GIter.map_map]
      simp only [Cx.Hom.comm] }
  map i := GIter.sheets_map n (fun p => (m p).f i)

namespace Hom

variable {B : CxSh S} {C : CxSh S}

@[implicit_reducible]
def step (u : A.Hom B) (n : ℕ) : (A.step n).Hom (B.step n) := stageMap n u.app

@[simp] lemma step_zero (n : ℕ) : (0 : A.Hom B).step n = 0 :=
  ext fun _ => Cx.Hom.ext fun _ x => GIter.zero_map x

@[simp] lemma step_add (u v : A.Hom B) (n : ℕ) :
    (u+v).step n = u.step n + v.step n :=
  ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.add_map (fun p => (u.app p).f i) (fun p => (v.app p).f i) x).symm

end Hom

@[implicit_reducible]
def stageArrow {Y : T.pt → Cx} (n : ℕ) (f : Geom T S)
    (m : ∀ p, X (f p) ⟶ₖ Y p) : (stage X n).Arrow (stage Y n) where
  base := f
  app _ := {
    f i := f.itAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (f.it n (fun p => (m p).f i) x) =
        f.it n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [f.map_it, f.it_map]
      simp only [Cx.Hom.comm] }
  map i := f.sheets_it (A := fun q => (X q).E i) n (fun p => (m p).f i)

@[implicit_reducible]
def Arrow.step {B : CxSh T} (u : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  stageArrow n u.base u.app

end CxSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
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

variable {w s : ℕ}

namespace Node

def port (p : Port) : Dart Unit := ((),p)

end Node

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

variable (X) [IsIntegral X]

instance instFieldFn : Field X.Fn := inferInstanceAs (Field X.functionField)

def ptFn : X.pt X.Fn := X.ptOs (genericPoint X)

/-- Generic evaluation of a raw section. -/
def atGen : X.Raw →+* X.Fn := Pi.evalRingHom X.Os (genericPoint X)

def toFn (x : X) : X.Os x →+* X.Fn :=
  algebraMap (X.presheaf.stalk x) X.functionField

lemma support_ptFn : X.ptFn.support = genericPoint X :=
  pt.support_ptOs _

lemma eval_ptFn (s : X.Raw) : X.ptFn.eval s = X.atGen s :=
  pt.eval_ptOs _ _

lemma ptFn_map_injective :
    Function.Injective (X.ptFn.map (B := A)) :=
  ptOs_map_injective _

lemma map_toFn (x : X) : (X.ptOs x).map (X.toFn x) = X.ptFn := by
  apply pt.ext
  exact SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

variable {X}

lemma RegAt.toFn {x : X} {s : X.Raw} (h : X.RegAt x s) :
    X.toFn x (s x) = X.atGen s := by
  rw [← pt.eval_ptOs x s, ← pt.eval_map_of_reg _ _ _ (by rwa [pt.support_ptOs]), map_toFn,
    eval_ptFn]

def pt.evalFn [IsLocalRing A] (x : X.pt A) (h : x.support = genericPoint X) :
    X.Fn →+* A :=
  x.evalOs' _ h

lemma pt.map_evalFn [IsLocalRing A] (x : X.pt A) (h : x.support = genericPoint X) :
    X.ptFn.map (x.evalFn h) = x :=
  x.ptOs_map_evalOs' _ _

namespace Hom

def spFn (π : X ⟶ Sp A) : A →+* X.Fn := π.spOs _

lemma pt_ptFn_sp (π : X ⟶ Sp A) : π.pt X.ptFn = Sp.pt π.spFn := π.pt_ptOs_sp _

@[reassoc]
lemma ptFn_comp_sp (π : X ⟶ Sp A) : X.ptFn.hom ≫ π = Sp.map π.spFn :=
  congrArg Scheme.pt.hom π.pt_ptFn_sp

variable [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

def mapFn : Y.Fn →+* X.Fn :=
  (f.pt X.ptFn).evalFn (by rw [Scheme.pt.support_pt, support_ptFn, f.genericPoint_map])

lemma pt_ptFn : f.pt X.ptFn = Y.ptFn.map f.mapFn :=
  (Scheme.pt.map_evalFn ..).symm

@[reassoc]
lemma ptFn_comp : X.ptFn.hom ≫ f = Sp.map f.mapFn ≫ Y.ptFn.hom :=
  congrArg Scheme.pt.hom f.pt_ptFn

open Scheme.pt

lemma atGen_rawMap (s : Y.Raw) : X.atGen (f.rawMap s) = f.mapFn (Y.atGen s) := by
  rw [← eval_ptFn, ← eval_pt, pt_ptFn, eval_map, eval_ptFn]

lemma mapFn_comp [IsIntegral Z] (g : Y ⟶ Z) [IsDominant g] :
    (f ≫ g).mapFn = f.mapFn.comp g.mapFn := by
  apply Z.ptFn_map_injective
  rw [← pt_ptFn, pt_comp, pt_ptFn, pt_map, pt_ptFn, map_map]

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionFieldExtension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field lemmas (finite generation, proper case extension)
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp A)

lemma essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := π.spFn.toAlgebra
    Algebra.EssFiniteType A X.Fn := by
  change π.spFn.EssFiniteType
  rw [← Sp.toRingHom_pt π.spFn, ← π.pt_ptFn_sp]
  exact (π.fpAt (genericPoint X)).essFiniteType_affine

lemma extends_ptFn [IsProper π] (V : ValuationSubring X.Fn)
    (h : ∀ a, π.spFn a ∈ V) :
    ∃ x : X.pt V, x.map (algebraMap V X.Fn) = X.ptFn := by
  obtain ⟨x, -, hx⟩ := (π.existsUnique_val (Sp.pt (π.spFn.codRestrict V h)) X.ptFn
    (by rw [π.pt_ptFn_sp, Sp.pt_map]; rfl)).exists
  exact ⟨x, hx⟩

end AlgebraicGeometry.Scheme.Hom
end


