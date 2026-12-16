-- Prove2me | Definitions.hex_1d.hex_21.Def_OAIQ844VE120
-- name    : OAIQ844VE120
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:30:11.2901+00:00
-- url     : https://prove2.me/theorems/1d212329-2824-5831-ab3b-c8c7d74efbf3
-- title:
--   Definitions bundle OAIQ844VE120 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 543 declarations of OpenAI's Lean: 287 definitions and 256 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_623`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.degree`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_4909_1_202` and 247 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HeightEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightEncoding.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_AsymptoticEstimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AsymptoticEstimates.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE083`, `OAIQ844VE086`, `OAIQ844VE092`, `OAIQ844VE094`, `OAIQ844VE095`, `OAIQ844VE096`, `OAIQ844VE097` and `OAIQ844VE098` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE138`, `OAIQ844VE139` and `OAIQ844VE140`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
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
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Definitions.hex_21.hex_3f.Def_OAIQ844VE083
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_f4.hex_cc.Def_OAIQ844VE092
import Definitions.hex_87.hex_c8.Def_OAIQ844VE094
import Definitions.hex_0c.hex_d7.Def_OAIQ844VE095
import Definitions.hex_bb.hex_34.Def_OAIQ844VE096
import Definitions.hex_17.hex_e6.Def_OAIQ844VE097
import Definitions.hex_d7.hex_7c.Def_OAIQ844VE098

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding heights from graph equations and local sections

Each of the two line bundles is presented by a pair of generating
systems. For each system, `Via.Valid` uses a cover of the preimage of
the source patch, graph equations for the lift, and tuples presenting
the projective map. `ViaHeight` combines the data for a pair. Conversion
to the height code is primitive recursive.

These presentations exist for each source patch. For the identity
modification one may give the tuples directly on that patch.
`Routes.Valid.realizes` also allows local recipes for the lift.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K} {G : Generator Y}

abbrev ViaHeight := Via × Via

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_3608_1_301 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_3608_1_68 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_3608_1_99 ec27162_3608_1_69) :=
  fun (A B : Real) ↦ ec27162_3608_1_256 A B ec27162_3608_1_69 (ec27162_3608_1_68 A) (ec27162_3608_1_206 A) (ec27162_3608_1_296 A B)

omit g in
theorem ec27162_3608_1_310 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_3608_1_255 A B) (ec27162_3608_1_54 A) ec27162_3608_1_178 → @Eq.{1} Real (ec27162_3608_1_68 A) (ec27162_3608_1_54 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_140 ec27162_3608_1_178) Bool.false :=
  fun (A B : Real) ↦ ec27162_3608_1_263 A B (ec27162_3608_1_68 A) (ec27162_3608_1_54 A) ec27162_3608_1_140 ec27162_3608_1_178 (ec27162_3608_1_301 A B)

end Setup

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_169 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec27162_7006_1_144 (nat_lit 1)

omit g in
theorem ec27162_7006_1_174 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec27162_7006_1_144 (nat_lit 0)

omit g in
theorem ec27162_7006_1_844 :
    ∀ (H K y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_753 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (H K : Real) ↦ ec27162_7006_1_169 (ec27162_7006_1_753 H K)

omit g in
theorem ec27162_7006_1_2947 :
    ∀ (H K y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_753 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (H K : Real) ↦ ec27162_7006_1_844 H K

omit g in
theorem ec27162_7006_1_3079 :
    ∀ (H K y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_753 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (H K : Real) ↦ ec27162_7006_1_2947 H K

omit g in
theorem ec27162_7006_1_3170 :
    ∀ (H K y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_753 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (H K : Real) ↦ ec27162_7006_1_3079 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_623 :
    Real → Nat :=
  fun (A : Real) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder ec27162_8072_1_181 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

omit g in
theorem ec27162_8072_1_2104 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_134 c)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_370 H c (ec27162_8072_1_1605 A D κ H c B K g) (ec27162_8072_1_1201 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2247 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) H (ec27162_8072_1_134 c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_134 c))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_795 H c (ec27162_8072_1_2104 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3450 :
    ∀ (H B : Real), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_3438 H B) :=
  fun (H B : Real) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_3411 H B) (ec27162_8072_1_3438 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_3411 H B) (ec27162_8072_1_3417 H B)) (ec27162_8072_1_3448 H B h)

omit g in
theorem ec27162_8072_1_4338 :
    ∀ (B T : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4252 B T) ec27162_8072_1_771 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) ec27162_8072_1_279 ec27162_8072_1_771 :=
  fun (B T : Real) ↦ @Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4252 B T) ec27162_8072_1_771) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) ec27162_8072_1_279 ec27162_8072_1_771) (@ec27162_8072_1_14 (ec27162_8072_1_4252 B T) ec27162_8072_1_279 (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) _a ec27162_8072_1_771) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec27162_8072_1_4252 B T) ec27162_8072_1_279 ec27162_8072_1_790 (@ec27162_8072_1_80 (ec27162_8072_1_4218 B T) (ec27162_8072_1_4223 B T) (ec27162_8072_1_4145 B T) (ec27162_8072_1_4219 B T) ec27162_8072_1_790 (@ec27162_8072_1_80 (ec27162_8072_1_4186 T) (ec27162_8072_1_4225 T) (ec27162_8072_1_1795 B) (ec27162_8072_1_2366 B) (ec27162_8072_1_4223 B T) (@ec27162_8072_1_2456 (ec27162_8072_1_4130 T) (ec27162_8072_1_4227 T) (ec27162_8072_1_4225 T) ec27162_8072_1_2933 (@ec27162_8072_1_2230 (ec27162_8072_1_3996 T) (ec27162_8072_1_4220 T) (ec27162_8072_1_4227 T) ec27162_8072_1_2436 (@ec27162_8072_1_44 T (ec27162_8072_1_4201 T) ec27162_8072_1_276 ec27162_8072_1_1528 (ec27162_8072_1_4220 T) (ec27162_8072_1_4299 T) ec27162_8072_1_1390 (@ec27162_8072_1_63 (ec27162_8072_1_4201 T) ec27162_8072_1_1528 ec27162_8072_1_1460 (ec27162_8072_1_4220 T) ec27162_8072_1_2657 (@ec27162_8072_1_19 (ec27162_8072_1_4201 T) ec27162_8072_1_790 (ec27162_8072_1_4201 T) ec27162_8072_1_568 (ec27162_8072_1_15 (ec27162_8072_1_4201 T))))) (@ec27162_8072_1_1296 (ec27162_8072_1_4220 T) (ec27162_8072_1_4227 T) ec27162_8072_1_790 (ec27162_8072_1_4227 T) (@ec27162_8072_1_1256 (ec27162_8072_1_4201 T) ec27162_8072_1_563 (ec27162_8072_1_4216 T) (ec27162_8072_1_4227 T) ec27162_8072_1_2612 (ec27162_8072_1_4268 T) (@ec27162_8072_1_966 (ec27162_8072_1_4216 T) (ec27162_8072_1_4216 T) ec27162_8072_1_563 (ec27162_8072_1_4224 T))) (ec27162_8072_1_49 (ec27162_8072_1_4220 T)) (ec27162_8072_1_15 (ec27162_8072_1_4227 T)))) (@ec27162_8072_1_1480 (ec27162_8072_1_4216 T) ec27162_8072_1_573 (ec27162_8072_1_4216 T) ec27162_8072_1_2510 (ec27162_8072_1_4224 T))) (ec27162_8072_1_2965 B) (@ec27162_8072_1_913 (ec27162_8072_1_4216 T) ec27162_8072_1_792 (ec27162_8072_1_2184 B) (ec27162_8072_1_4223 B T) ec27162_8072_1_2582 (ec27162_8072_1_2616 B (ec27162_8072_1_4187 T) (ec27162_8072_1_2210 B)))) (@ec27162_8072_1_2464 B (ec27162_8072_1_1563 T) (ec27162_8072_1_4216 T) (ec27162_8072_1_4219 B T) (ec27162_8072_1_2954 B) (@ec27162_8072_1_2015 T (ec27162_8072_1_4201 T) (ec27162_8072_1_4216 T) ec27162_8072_1_2118 (ec27162_8072_1_4299 T) (@ec27162_8072_1_1296 (ec27162_8072_1_4201 T) (ec27162_8072_1_4216 T) ec27162_8072_1_790 (ec27162_8072_1_4216 T) (ec27162_8072_1_4268 T) (ec27162_8072_1_49 (ec27162_8072_1_4201 T)) (ec27162_8072_1_4229 T))) (@ec27162_8072_1_2225 B (ec27162_8072_1_4216 T) (ec27162_8072_1_4192 T ec27162_8072_1_790) (ec27162_8072_1_4219 B T) (@ec27162_8072_1_68 (ec27162_8072_1_4187 T) ec27162_8072_1_790 (ec27162_8072_1_4162 T) ec27162_8072_1_790 (@ec27162_8072_1_96 T ec27162_8072_1_784 ec27162_8072_1_780 ec27162_8072_1_563 ec27162_8072_1_2557) ec27162_8072_1_115) (ec27162_8072_1_2623 B (ec27162_8072_1_4162 T) (ec27162_8072_1_2227 B)))) (@ec27162_8072_1_38 (ec27162_8072_1_4187 T) (ec27162_8072_1_2184 B) (ec27162_8072_1_4162 T) (ec27162_8072_1_2207 B) ec27162_8072_1_790 (ec27162_8072_1_1266 T ec27162_8072_1_784 ec27162_8072_1_2581) (ec27162_8072_1_2787 B))) ec27162_8072_1_1346))

omit g in
theorem ec27162_8072_1_4460 :
    ∀ (B T : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4252 B T) ec27162_8072_1_771 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) ec27162_8072_1_279 ec27162_8072_1_771 :=
  fun (B T : Real) ↦ ec27162_8072_1_4338 B T

omit g in
theorem ec27162_8072_1_4846 :
    ∀ (B T : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) (ec27162_8072_1_4252 B T) ec27162_8072_1_771 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec27162_8072_1_26) ec27162_8072_1_279 ec27162_8072_1_771 :=
  fun (B T : Real) ↦ ec27162_8072_1_4460 B T

omit g in
theorem ec27162_8072_1_5298 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ @ec27162_8072_1_550 T fun (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) T ec27162_8072_1_276) ↦ ec27162_8072_1_454 (ec27162_8072_1_4846 B T (@ec27162_8072_1_202 (ec27162_8072_1_728 (ec27162_8072_1_4158 T) (ec27162_8072_1_1795 B)) (ec27162_8072_1_4145 B T) ec27162_8072_1_771 (@ec27162_8072_1_202 (ec27162_8072_1_4158 T) (ec27162_8072_1_1795 B) ec27162_8072_1_771 (@ec27162_8072_1_2035 (ec27162_8072_1_4153 T) ec27162_8072_1_2645 (@ec27162_8072_1_213 (ec27162_8072_1_3996 T) ec27162_8072_1_1125 (@ec27162_8072_1_170 T ec27162_8072_1_276 a) ec27162_8072_1_2424)) (ec27162_8072_1_3953 A D κ H c B K g)) (ec27162_8072_1_4693 B T (ec27162_8072_1_4689 B T (ec27162_8072_1_4711 B T lo) ec27162_8072_1_2424))))

omit g in
theorem ec27162_8072_1_5602 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_5298 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_5907 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_5602 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_6190 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_5907 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_6384 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_6190 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_6574 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_6384 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_6768 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_6574 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_6961 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_6768 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_7150 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_6961 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_7340 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec27162_8072_1_276 T :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) ↦ ec27162_8072_1_7150 A D κ H c B K g T lo

omit g in
theorem ec27162_8072_1_7708 :
    ∀ (H B : Real) (θ : Int), Not (@LE.le.{0} Real Real.instLE (ec27162_8072_1_3606 θ) (ec27162_8072_1_7423 H B)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_569 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_3606 θ)) :=
  fun (H B : Real) (θ : Int) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_8072_1_3606 θ) (ec27162_8072_1_7423 H B))) ↦ ec27162_8072_1_787 H B (ec27162_8072_1_3606 θ) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_8072_1_3606 θ) (ec27162_8072_1_7423 H B) h) (ec27162_8072_1_598 H B)

omit g in
theorem ec27162_8072_1_7709 :
    ∀ (H B : Real) (θ : Int), Not (@LE.le.{0} Real Real.instLE (ec27162_8072_1_3606 θ) (ec27162_8072_1_7423 H B)) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_785 H B) (ec27162_8072_1_3646 θ) :=
  fun (H B : Real) (θ : Int) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_8072_1_3606 θ) (ec27162_8072_1_7423 H B))) ↦ ec27162_8072_1_833 H B (ec27162_8072_1_3646 θ) (ec27162_8072_1_7708 H B θ h)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

variable (P : ProbeParameters)

def degree (u v : ℕ) := 1 + 2 * u + 4 * (v * P.σ.n)

theorem ec4604_4909_1_11 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.zeta_pos (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_4909_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_29

@[reducible] noncomputable def ec4604_4909_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_31

@[reducible] noncomputable def ec4604_4909_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_31

@[reducible] noncomputable def ec4604_4909_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_22

@[reducible] noncomputable def ec4604_4909_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_22

@[reducible] noncomputable def ec4604_4909_1_48 :
    Nat :=
  ec4604_4909_1_37 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_49 :
    Nat :=
  ec4604_4909_1_34 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_53 :
    Nat :=
  ec4604_4909_1_40 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_56 :
    Nat :=
  ec4604_4909_1_38 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_54

@[reducible] noncomputable def ec4604_4909_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_54

@[reducible] noncomputable def ec4604_4909_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_4909_1_49

@[reducible] noncomputable def ec4604_4909_1_77 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_56

@[reducible] noncomputable def ec4604_4909_1_78 :
    Nat :=
  ec4604_4909_1_40 ec4604_4909_1_14

@[reducible] noncomputable def ec4604_4909_1_80 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec4604_4909_1_48

@[reducible] noncomputable def ec4604_4909_1_81 :
    Nat :=
  ec4604_4909_1_34 ec4604_4909_1_2

@[reducible] noncomputable def ec4604_4909_1_82 :
    Nat :=
  ec4604_4909_1_70 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_83 :
    Nat :=
  ec4604_4909_1_61 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_86 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_4909_1_53

@[reducible] noncomputable def ec4604_4909_1_94 :
    Nat :=
  ec4604_4909_1_70 ec4604_4909_1_3

@[reducible] noncomputable def ec4604_4909_1_95 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4604_4909_1_83

@[reducible] noncomputable def ec4604_4909_1_103 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_82

@[reducible] noncomputable def ec4604_4909_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657598)) ec4604_4909_1_73

@[reducible] noncomputable def ec4604_4909_1_112 :
    Nat :=
  ec4604_4909_1_12 ec4604_4909_1_86

@[reducible] noncomputable def ec4604_4909_1_113 :
    Nat :=
  ec4604_4909_1_70 ec4604_4909_1_28

@[reducible] noncomputable def ec4604_4909_1_119 :
    Nat :=
  ec4604_4909_1_61 ec4604_4909_1_28

@[reducible] noncomputable def ec4604_4909_1_127 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_4909_1_119

@[reducible] noncomputable def ec4604_4909_1_140 :
    Nat :=
  Nat.add ec4604_4909_1_80 ec4604_4909_1_81

@[reducible] noncomputable def ec4604_4909_1_145 :
    Nat :=
  Nat.add ec4604_4909_1_77 ec4604_4909_1_78

@[reducible] noncomputable def ec4604_4909_1_154 :
    Nat :=
  Nat.add ec4604_4909_1_94 ec4604_4909_1_103

@[reducible] noncomputable def ec4604_4909_1_161 :
    Nat :=
  Nat.add ec4604_4909_1_95 ec4604_4909_1_113

@[reducible] noncomputable def ec4604_4909_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160

@[reducible] noncomputable def ec4604_4909_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_160

@[reducible] noncomputable def ec4604_4909_1_167 :
    Nat :=
  ec4604_4909_1_164 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_168 :
    Nat :=
  ec4604_4909_1_163 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec4604_4909_1_161

@[reducible] noncomputable def ec4604_4909_1_172 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_6

@[reducible] noncomputable def ec4604_4909_1_174 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_6

@[reducible] noncomputable def ec4604_4909_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_173

@[reducible] noncomputable def ec4604_4909_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173

@[reducible] noncomputable def ec4604_4909_1_177 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4604_4909_1_174

@[reducible] noncomputable def ec4604_4909_1_179 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_26

@[reducible] noncomputable def ec4604_4909_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_4909_1_172

@[reducible] noncomputable def ec4604_4909_1_181 :
    Nat :=
  ec4604_4909_1_176 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_182 :
    Nat :=
  ec4604_4909_1_175 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_183 :
    Nat :=
  Nat.mul (nat_lit 70) ec4604_4909_1_172

@[reducible] noncomputable def ec4604_4909_1_185 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_172

@[reducible] noncomputable def ec4604_4909_1_187 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_26

@[reducible] noncomputable def ec4604_4909_1_189 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_179

@[reducible] noncomputable def ec4604_4909_1_190 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_1

@[reducible] noncomputable def ec4604_4909_1_191 :
    Nat :=
  Nat.mul (nat_lit 16) ec4604_4909_1_181

@[reducible] noncomputable def ec4604_4909_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_4909_1_181

@[reducible] noncomputable def ec4604_4909_1_193 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_43

@[reducible] noncomputable def ec4604_4909_1_194 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_181

@[reducible] noncomputable def ec4604_4909_1_195 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec4604_4909_1_182

@[reducible] noncomputable def ec4604_4909_1_196 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_43

@[reducible] noncomputable def ec4604_4909_1_197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2076887052148923960369910924501319679)) ec4604_4909_1_180

@[reducible] noncomputable def ec4604_4909_1_201 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_79

@[reducible] noncomputable def ec4604_4909_1_202 :
    Nat :=
  Nat.mul (nat_lit 4) ec4604_4909_1_193

@[reducible] noncomputable def ec4604_4909_1_203 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_30

@[reducible] noncomputable def ec4604_4909_1_204 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_4909_1_196

@[reducible] noncomputable def ec4604_4909_1_205 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_79

@[reducible] noncomputable def ec4604_4909_1_207 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_30

@[reducible] noncomputable def ec4604_4909_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1267648182376590171138827484671)) ec4604_4909_1_192

@[reducible] noncomputable def ec4604_4909_1_209 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_105

@[reducible] noncomputable def ec4604_4909_1_212 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_52

@[reducible] noncomputable def ec4604_4909_1_213 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_105

@[reducible] noncomputable def ec4604_4909_1_214 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_52

@[reducible] noncomputable def ec4604_4909_1_215 :
    Nat :=
  Nat.add ec4604_4909_1_127 ec4604_4909_1_154

@[reducible] noncomputable def ec4604_4909_1_216 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_85

@[reducible] noncomputable def ec4604_4909_1_217 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_85

@[reducible] noncomputable def ec4604_4909_1_218 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_123

@[reducible] noncomputable def ec4604_4909_1_219 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_213

@[reducible] noncomputable def ec4604_4909_1_220 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_123

@[reducible] noncomputable def ec4604_4909_1_221 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_92

@[reducible] noncomputable def ec4604_4909_1_222 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_130

@[reducible] noncomputable def ec4604_4909_1_223 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_130

@[reducible] noncomputable def ec4604_4909_1_224 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_92

@[reducible] noncomputable def ec4604_4909_1_225 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_114

@[reducible] noncomputable def ec4604_4909_1_226 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_136

@[reducible] noncomputable def ec4604_4909_1_227 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_114

@[reducible] noncomputable def ec4604_4909_1_228 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_136

@[reducible] noncomputable def ec4604_4909_1_229 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_4909_1_221

@[reducible] noncomputable def ec4604_4909_1_234 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_142

@[reducible] noncomputable def ec4604_4909_1_236 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_124

@[reducible] noncomputable def ec4604_4909_1_237 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_124

@[reducible] noncomputable def ec4604_4909_1_239 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_4909_1_226

@[reducible] noncomputable def ec4604_4909_1_240 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_142

@[reducible] noncomputable def ec4604_4909_1_241 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_135

@[reducible] noncomputable def ec4604_4909_1_242 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_148

@[reducible] noncomputable def ec4604_4909_1_243 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_4909_1_234

@[reducible] noncomputable def ec4604_4909_1_244 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_135

@[reducible] noncomputable def ec4604_4909_1_245 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_148

@[reducible] noncomputable def ec4604_4909_1_246 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_236

@[reducible] noncomputable def ec4604_4909_1_247 :
    Nat :=
  ec4604_4909_1_163 ec4604_4909_1_156

@[reducible] noncomputable def ec4604_4909_1_248 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_141

@[reducible] noncomputable def ec4604_4909_1_249 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_141

@[reducible] noncomputable def ec4604_4909_1_250 :
    Nat :=
  ec4604_4909_1_164 ec4604_4909_1_156

@[reducible] noncomputable def ec4604_4909_1_251 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_147

@[reducible] noncomputable def ec4604_4909_1_252 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_247

@[reducible] noncomputable def ec4604_4909_1_254 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_147

@[reducible] noncomputable def ec4604_4909_1_257 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_151

@[reducible] noncomputable def ec4604_4909_1_258 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_151

@[reducible] noncomputable def ec4604_4909_1_260 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_159

theorem ec4604_4909_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_4909_1_259 P e) → @LE.le.{0} Real Real.instLE x (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec4604_4909_1_259 P e)

theorem ec4604_4909_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_4909_1_259 P e) → @LE.le.{0} Real Real.instLE y (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec4604_4909_1_259 P e)

@[reducible] noncomputable def ec4604_4909_1_263 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_4909_1_257

theorem ec4604_4909_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (ec4604_4909_1_259 P e) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec4604_4909_1_259 P e)

@[reducible] noncomputable def ec4604_4909_1_265 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_159

theorem ec4604_4909_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec4604_4909_1_259 P e) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec4604_4909_1_259 P e)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec4604_4909_1_259 P e)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec4604_4909_1_259 P e) (nat_lit 1048576)

theorem ec4604_4909_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e)

theorem ec4604_4909_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) n x → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) x :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec4604_4909_1_259 P e)

theorem ec4604_4909_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec4604_4909_1_259 P e)

@[reducible] noncomputable def ec4604_4909_1_270 :
    Nat :=
  ec4604_4909_1_175 ec4604_4909_1_169

@[reducible] noncomputable def ec4604_4909_1_271 :
    Nat :=
  Nat.mul (nat_lit 8) ec4604_4909_1_265

@[reducible] noncomputable def ec4604_4909_1_272 :
    Nat :=
  ec4604_4909_1_176 ec4604_4909_1_169

@[reducible] noncomputable def ec4604_4909_1_273 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_4909_1_270

@[reducible] noncomputable def ec4604_4909_1_274 :
    Nat :=
  Nat.add ec4604_4909_1_204 ec4604_4909_1_183

@[reducible] noncomputable def ec4604_4909_1_276 :
    Nat :=
  Nat.add ec4604_4909_1_207 ec4604_4909_1_194

@[reducible] noncomputable def ec4604_4909_1_277 :
    Nat :=
  Nat.add ec4604_4909_1_190 ec4604_4909_1_207

@[reducible] noncomputable def ec4604_4909_1_278 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476735)) ec4604_4909_1_274

@[reducible] noncomputable def ec4604_4909_1_280 :
    Nat :=
  Nat.add ec4604_4909_1_205 ec4604_4909_1_202

@[reducible] noncomputable def ec4604_4909_1_281 :
    Nat :=
  ec4604_4909_1_17 ec4604_4909_1_277

@[reducible] noncomputable def ec4604_4909_1_282 :
    Nat :=
  Nat.add ec4604_4909_1_189 ec4604_4909_1_220

@[reducible] noncomputable def ec4604_4909_1_283 :
    Nat :=
  Nat.add ec4604_4909_1_222 ec4604_4909_1_185

@[reducible] noncomputable def ec4604_4909_1_284 :
    Nat :=
  Nat.add ec4604_4909_1_216 ec4604_4909_1_194

@[reducible] noncomputable def ec4604_4909_1_285 :
    Nat :=
  Nat.add ec4604_4909_1_223 ec4604_4909_1_187

@[reducible] noncomputable def ec4604_4909_1_286 :
    Nat :=
  Nat.add ec4604_4909_1_195 ec4604_4909_1_224

@[reducible] noncomputable def ec4604_4909_1_287 :
    Nat :=
  Nat.add ec4604_4909_1_177 ec4604_4909_1_228

@[reducible] noncomputable def ec4604_4909_1_288 :
    Nat :=
  Nat.add ec4604_4909_1_228 ec4604_4909_1_185

@[reducible] noncomputable def ec4604_4909_1_289 :
    Nat :=
  ec4604_4909_1_5 ec4604_4909_1_282

theorem ec4604_4909_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_22 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)

@[reducible] noncomputable def ec4604_4909_1_292 :
    Nat :=
  Nat.add ec4604_4909_1_212 ec4604_4909_1_216

theorem ec4604_4909_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_22 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)

theorem ec4604_4909_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) ec4604_4909_1_22 (ec4604_4909_1_279 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)

@[reducible] noncomputable def ec4604_4909_1_295 :
    Nat :=
  Nat.add ec4604_4909_1_250 ec4604_4909_1_167

@[reducible] noncomputable def ec4604_4909_1_296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68719345663)) ec4604_4909_1_286

@[reducible] noncomputable def ec4604_4909_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112588272697343924)) ec4604_4909_1_287

@[reducible] noncomputable def ec4604_4909_1_298 :
    Nat :=
  Nat.add ec4604_4909_1_219 ec4604_4909_1_220

@[reducible] noncomputable def ec4604_4909_1_299 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec4604_4909_1_292

@[reducible] noncomputable def ec4604_4909_1_300 :
    Nat :=
  Nat.add ec4604_4909_1_209 ec4604_4909_1_228

@[reducible] noncomputable def ec4604_4909_1_301 :
    Nat :=
  ec4604_4909_1_5 ec4604_4909_1_298

@[reducible] noncomputable def ec4604_4909_1_302 :
    Nat :=
  Nat.add ec4604_4909_1_248 ec4604_4909_1_191

@[reducible] noncomputable def ec4604_4909_1_303 :
    Nat :=
  Nat.add ec4604_4909_1_246 ec4604_4909_1_214

@[reducible] noncomputable def ec4604_4909_1_304 :
    Nat :=
  Nat.add ec4604_4909_1_218 ec4604_4909_1_240

@[reducible] noncomputable def ec4604_4909_1_305 :
    Nat :=
  ec4604_4909_1_16 ec4604_4909_1_302

@[reducible] noncomputable def ec4604_4909_1_306 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199)) ec4604_4909_1_304

@[reducible] noncomputable def ec4604_4909_1_307 :
    Nat :=
  Nat.add ec4604_4909_1_252 ec4604_4909_1_220

@[reducible] noncomputable def ec4604_4909_1_308 :
    Nat :=
  Nat.add ec4604_4909_1_263 ec4604_4909_1_214

@[reducible] noncomputable def ec4604_4909_1_309 :
    Nat :=
  Nat.add ec4604_4909_1_237 ec4604_4909_1_244

@[reducible] noncomputable def ec4604_4909_1_310 :
    Nat :=
  Nat.add ec4604_4909_1_217 ec4604_4909_1_258

@[reducible] noncomputable def ec4604_4909_1_311 :
    Nat :=
  ec4604_4909_1_5 ec4604_4909_1_307

@[reducible] noncomputable def ec4604_4909_1_313 :
    Nat :=
  Nat.add ec4604_4909_1_285 ec4604_4909_1_168

@[reducible] noncomputable def ec4604_4909_1_314 :
    Nat :=
  Nat.add ec4604_4909_1_227 ec4604_4909_1_272

@[reducible] noncomputable def ec4604_4909_1_315 :
    Nat :=
  Nat.add ec4604_4909_1_249 ec4604_4909_1_251

@[reducible] noncomputable def ec4604_4909_1_316 :
    Nat :=
  ec4604_4909_1_4 ec4604_4909_1_313

@[reducible] noncomputable def ec4604_4909_1_317 :
    Nat :=
  ec4604_4909_1_12 ec4604_4909_1_314

@[reducible] noncomputable def ec4604_4909_1_320 :
    Nat :=
  Nat.add ec4604_4909_1_197 ec4604_4909_1_278

@[reducible] noncomputable def ec4604_4909_1_326 :
    Nat :=
  Nat.add ec4604_4909_1_254 ec4604_4909_1_271

@[reducible] noncomputable def ec4604_4909_1_327 :
    Nat :=
  ec4604_4909_1_16 ec4604_4909_1_326

@[reducible] noncomputable def ec4604_4909_1_328 :
    Nat :=
  Nat.add ec4604_4909_1_201 ec4604_4909_1_300

@[reducible] noncomputable def ec4604_4909_1_329 :
    Nat :=
  Nat.add ec4604_4909_1_229 ec4604_4909_1_284

@[reducible] noncomputable def ec4604_4909_1_330 :
    Nat :=
  Nat.add ec4604_4909_1_208 ec4604_4909_1_299

@[reducible] noncomputable def ec4604_4909_1_331 :
    Nat :=
  Nat.add ec4604_4909_1_239 ec4604_4909_1_283

@[reducible] noncomputable def ec4604_4909_1_332 :
    Nat :=
  Nat.add ec4604_4909_1_242 ec4604_4909_1_280

@[reducible] noncomputable def ec4604_4909_1_333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048573)) ec4604_4909_1_329

@[reducible] noncomputable def ec4604_4909_1_334 :
    Nat :=
  ec4604_4909_1_4 ec4604_4909_1_328

@[reducible] noncomputable def ec4604_4909_1_335 :
    Nat :=
  ec4604_4909_1_4 ec4604_4909_1_332

@[reducible] noncomputable def ec4604_4909_1_336 :
    Nat :=
  ec4604_4909_1_4 ec4604_4909_1_331

@[reducible] noncomputable def ec4604_4909_1_338 :
    Nat :=
  Nat.add ec4604_4909_1_243 ec4604_4909_1_288

@[reducible] noncomputable def ec4604_4909_1_339 :
    Nat :=
  Nat.add ec4604_4909_1_295 ec4604_4909_1_245

@[reducible] noncomputable def ec4604_4909_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec4604_4909_1_338

@[reducible] noncomputable def ec4604_4909_1_341 :
    Nat :=
  ec4604_4909_1_4 ec4604_4909_1_339

@[reducible] noncomputable def ec4604_4909_1_342 :
    Nat :=
  Nat.add ec4604_4909_1_273 ec4604_4909_1_276

@[reducible] noncomputable def ec4604_4909_1_343 :
    Nat :=
  ec4604_4909_1_17 ec4604_4909_1_342

@[reducible] noncomputable def ec4604_4909_1_344 :
    Nat :=
  Nat.add ec4604_4909_1_203 ec4604_4909_1_315

@[reducible] noncomputable def ec4604_4909_1_345 :
    Nat :=
  Nat.add ec4604_4909_1_309 ec4604_4909_1_225

@[reducible] noncomputable def ec4604_4909_1_346 :
    Nat :=
  ec4604_4909_1_16 ec4604_4909_1_344

@[reducible] noncomputable def ec4604_4909_1_347 :
    Nat :=
  ec4604_4909_1_12 ec4604_4909_1_345

@[reducible] noncomputable def ec4604_4909_1_348 :
    Nat :=
  Nat.add ec4604_4909_1_310 ec4604_4909_1_241

@[reducible] noncomputable def ec4604_4909_1_349 :
    Nat :=
  ec4604_4909_1_12 ec4604_4909_1_348

theorem ec4604_4909_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (ec4604_4909_1_133 P) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_261 P e (ec4604_4909_1_133 P) (ec4604_4909_1_210 P e) (ec4604_4909_1_264 P e)

theorem ec4604_4909_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (ec4604_4909_1_210 P e) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_262 P e (ec4604_4909_1_133 P) (ec4604_4909_1_210 P e) (ec4604_4909_1_264 P e)

@[reducible] noncomputable def ec4604_4909_1_352 :
    Nat :=
  Nat.add ec4604_4909_1_311 ec4604_4909_1_289

@[reducible] noncomputable def ec4604_4909_1_353 :
    Nat :=
  Nat.add ec4604_4909_1_301 ec4604_4909_1_320

@[reducible] noncomputable def ec4604_4909_1_354 :
    Nat :=
  Nat.add ec4604_4909_1_281 ec4604_4909_1_330

@[reducible] noncomputable def ec4604_4909_1_355 :
    Nat :=
  Nat.add ec4604_4909_1_327 ec4604_4909_1_303

@[reducible] noncomputable def ec4604_4909_1_356 :
    Nat :=
  Nat.add ec4604_4909_1_341 ec4604_4909_1_297

@[reducible] noncomputable def ec4604_4909_1_357 :
    Nat :=
  Nat.add ec4604_4909_1_343 ec4604_4909_1_296

theorem ec4604_4909_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) ec4604_4909_1_14 ec4604_4909_1_110 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) ec4604_4909_1_14 (ec4604_4909_1_259 P e) ec4604_4909_1_110 (ec4604_4909_1_294 P e)

@[reducible] noncomputable def ec4604_4909_1_359 :
    Nat :=
  Nat.add ec4604_4909_1_346 ec4604_4909_1_305

@[reducible] noncomputable def ec4604_4909_1_360 :
    Nat :=
  Nat.add ec4604_4909_1_340 ec4604_4909_1_316

@[reducible] noncomputable def ec4604_4909_1_361 :
    Nat :=
  Nat.add ec4604_4909_1_334 ec4604_4909_1_335

@[reducible] noncomputable def ec4604_4909_1_362 :
    Nat :=
  Nat.add ec4604_4909_1_347 ec4604_4909_1_317

theorem ec4604_4909_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (ec4604_4909_1_126 P e) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_262 P e ec4604_4909_1_149 (ec4604_4909_1_126 P e) (ec4604_4909_1_351 P e)

@[reducible] noncomputable def ec4604_4909_1_364 :
    Nat :=
  Nat.add ec4604_4909_1_306 ec4604_4909_1_352

@[reducible] noncomputable def ec4604_4909_1_365 :
    Nat :=
  Nat.add ec4604_4909_1_333 ec4604_4909_1_349

theorem ec4604_4909_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_25 P))) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ (ec4604_4909_1_266 P e (ec4604_4909_1_25 P) (ec4604_4909_1_262 P e ec4604_4909_1_58 (ec4604_4909_1_46 P) (ec4604_4909_1_350 P e))).2

@[reducible] noncomputable def ec4604_4909_1_369 :
    Nat :=
  Nat.add ec4604_4909_1_336 ec4604_4909_1_360

@[reducible] noncomputable def ec4604_4909_1_370 :
    Nat :=
  Nat.add ec4604_4909_1_308 ec4604_4909_1_365

theorem ec4604_4909_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_18 P))) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ (ec4604_4909_1_266 P e (ec4604_4909_1_18 P) (ec4604_4909_1_261 P e (ec4604_4909_1_35 P) (ec4604_4909_1_67 e) (ec4604_4909_1_363 P e))).2

@[reducible] noncomputable def ec4604_4909_1_372 :
    Nat :=
  Nat.add ec4604_4909_1_359 ec4604_4909_1_355

@[reducible] noncomputable def ec4604_4909_1_374 :
    Nat :=
  Nat.add ec4604_4909_1_353 ec4604_4909_1_364

@[reducible] noncomputable def ec4604_4909_1_375 :
    Nat :=
  Nat.add ec4604_4909_1_356 ec4604_4909_1_361

@[reducible] noncomputable def ec4604_4909_1_376 :
    Nat :=
  Nat.add ec4604_4909_1_362 ec4604_4909_1_357

@[reducible] noncomputable def ec4604_4909_1_377 :
    Nat :=
  Nat.add ec4604_4909_1_354 ec4604_4909_1_372

@[reducible] noncomputable def ec4604_4909_1_378 :
    Nat :=
  Nat.add ec4604_4909_1_369 ec4604_4909_1_375

@[reducible] noncomputable def ec4604_4909_1_379 :
    Nat :=
  Nat.add ec4604_4909_1_370 ec4604_4909_1_376

theorem ec4604_4909_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e) (Nat.add ec4604_4909_1_112 ec4604_4909_1_145) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) (nat_lit 0) (ec4604_4909_1_38 ec4604_4909_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_4909_1_290 P e)) (ec4604_4909_1_293 P e ec4604_4909_1_14 (ec4604_4909_1_259 P e) ec4604_4909_1_110 (ec4604_4909_1_294 P e)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_290 P e) ec4604_4909_1_112 ec4604_4909_1_145 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_290 P e) ec4604_4909_1_86 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_290 P e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_36 (nat_lit 0) ec4604_4909_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_4909_1_290 P e)) (ec4604_4909_1_291 P e (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_4909_1_358 P e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_4909_1_290 P e) ec4604_4909_1_68 (ec4604_4909_1_259 P e) ec4604_4909_1_77 ec4604_4909_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_290 P e) ec4604_4909_1_36 ec4604_4909_1_56 (nat_lit 1048576) (ec4604_4909_1_293 P e (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_4909_1_358 P e))) (ec4604_4909_1_291 P e ec4604_4909_1_14 (ec4604_4909_1_259 P e) ec4604_4909_1_110 (ec4604_4909_1_294 P e)) (ec4604_4909_1_266 P e ec4604_4909_1_36 (ec4604_4909_1_261 P e ec4604_4909_1_58 (ec4604_4909_1_46 P) (ec4604_4909_1_350 P e))).1)))

theorem ec4604_4909_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_380 P e

theorem ec4604_4909_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) n x → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) x :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_268 P e

theorem ec4604_4909_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_25 P))) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_366 P e

theorem ec4604_4909_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_259 P e) → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_267 P e

theorem ec4604_4909_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_18 P))) (ec4604_4909_1_259 P e) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_371 P e

theorem ec4604_4909_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_269 P e

theorem ec4604_4909_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) (x : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec4604_4909_1_259 P e) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec4604_4909_1_259 P e)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec4604_4909_1_259 P e)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_266 P e

theorem ec4604_4909_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec4604_4909_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_8 i) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_8 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_4909_1_405 P i).2.2.2.2

theorem ec4604_4909_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)

theorem ec4604_4909_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_9 P) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_4909_1_399 P i) → @LE.le.{0} Real Real.instLE (ec4604_4909_1_399 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_4909_1_418 P i).2.2.2.2

theorem ec4604_4909_1_421 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_31 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)

theorem ec4604_4909_1_422 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_31 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)

theorem ec4604_4909_1_424 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) ec4604_4909_1_31 (ec4604_4909_1_413 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)

theorem ec4604_4909_1_426 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_425 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_425 i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_425 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_425 i)

theorem ec4604_4909_1_441 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) ec4604_4909_1_54 (ec4604_4909_1_440 i) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)

theorem ec4604_4909_1_442 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) d t :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)

theorem ec4604_4909_1_443 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_54 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)

theorem ec4604_4909_1_444 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_54 d) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)

theorem ec4604_4909_1_446 :
    ∀ (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_445 i) (Nat.add k l) Bool.true :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_445 i)

theorem ec4604_4909_1_448 :
    ∀ (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_445 i)

theorem ec4604_4909_1_450 :
    ∀ (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) ec4604_4909_1_36 ec4604_4909_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_445 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_4909_1_36) (Nat.mul n ec4604_4909_1_82) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_4909_1_445 i) ec4604_4909_1_36 ec4604_4909_1_82

theorem ec4604_4909_1_453 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) ec4604_4909_1_2 ec4604_4909_1_106 :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) ec4604_4909_1_2 (ec4604_4909_1_398 i) ec4604_4909_1_106 (ec4604_4909_1_424 i)

theorem ec4604_4909_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_397 P e) (nat_lit 3) (ec4604_4909_1_8 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ @id.{0} (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_397 P e) (nat_lit 3) (ec4604_4909_1_8 i)) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here.{0} Nat ec4604_4909_1_7 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_397 P e) (nat_lit 3) (ec4604_4909_1_8 i)) (ec4604_4909_1_275 P e) i genericMarker.1.2.1.1.1.1)

theorem ec4604_4909_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_390 P e (nat_lit 2) (ec4604_4909_1_8 i) (ec4604_4909_1_454 P e i genericMarker)

theorem ec4604_4909_1_461 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)) ec4604_4909_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_31 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec4604_4909_1_421 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630404)) (ec4604_4909_1_453 i)

theorem ec4604_4909_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) (ec4604_4909_1_398 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_383 P e (nat_lit 2) (ec4604_4909_1_398 i) (ec4604_4909_1_457 P e i genericMarker)

theorem ec4604_4909_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_398 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_390 P e (nat_lit 1) (ec4604_4909_1_398 i) (ec4604_4909_1_457 P e i genericMarker)

theorem ec4604_4909_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ (ec4604_4909_1_405 P i).1 (ec4604_4909_1_388 P e (ec4604_4909_1_8 i) (ec4604_4909_1_382 P e) (ec4604_4909_1_383 P e (nat_lit 3) (ec4604_4909_1_8 i) (ec4604_4909_1_454 P e i genericMarker))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P)

theorem ec4604_4909_1_468 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) ec4604_4909_1_28 (ec4604_4909_1_415 i) :=
  fun (i : Nat) ↦ ec4604_4909_1_442 i ec4604_4909_1_28 (ec4604_4909_1_402 i) (ec4604_4909_1_415 i) (ec4604_4909_1_441 i)

theorem ec4604_4909_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ (ec4604_4909_1_412 P i).2.2.2.2.2.2.1 (ec4604_4909_1_465 P e i genericMarker)

theorem ec4604_4909_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (ec4604_4909_1_259 P e) (ec4604_4909_1_414 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_383 P e (nat_lit 0) (ec4604_4909_1_414 i) (ec4604_4909_1_390 P e (nat_lit 0) (ec4604_4909_1_402 i) (ec4604_4909_1_463 P e i genericMarker))

theorem ec4604_4909_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_402 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_388 P e (ec4604_4909_1_402 i) (ec4604_4909_1_382 P e) (ec4604_4909_1_383 P e (nat_lit 1) (ec4604_4909_1_402 i) (ec4604_4909_1_463 P e i genericMarker))

theorem ec4604_4909_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_398 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_398 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_4909_1_398 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_398 i) (ec4604_4909_1_388 P e (ec4604_4909_1_398 i) (ec4604_4909_1_382 P e) (ec4604_4909_1_462 P e i genericMarker)))

theorem ec4604_4909_1_482 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) ec4604_4909_1_3 ec4604_4909_1_101 :=
  fun (i : Nat) ↦ ec4604_4909_1_442 i ec4604_4909_1_3 (ec4604_4909_1_398 i) ec4604_4909_1_101 (ec4604_4909_1_468 i)

theorem ec4604_4909_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)

theorem ec4604_4909_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)

theorem ec4604_4909_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)

theorem ec4604_4909_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)

theorem ec4604_4909_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_4909_1_487 P e i)

theorem ec4604_4909_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) ec4604_4909_1_36 ec4604_4909_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_4909_1_36) (Nat.mul n ec4604_4909_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_499 P e i ec4604_4909_1_36 ec4604_4909_1_172

theorem ec4604_4909_1_505 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)) ec4604_4909_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_54 (nat_lit 1)) :=
  fun (i : Nat) ↦ ec4604_4909_1_443 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec4604_4909_1_482 i)

theorem ec4604_4909_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)

theorem ec4604_4909_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_173 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)

theorem ec4604_4909_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)

theorem ec4604_4909_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)

theorem ec4604_4909_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_511 P e i)

theorem ec4604_4909_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) ec4604_4909_1_36 ec4604_4909_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4604_4909_1_36) (Nat.mul n ec4604_4909_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_513 P e i ec4604_4909_1_36 ec4604_4909_1_181

theorem ec4604_4909_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_156 (ec4604_4909_1_484 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_156 (ec4604_4909_1_25 P) (ec4604_4909_1_484 P e i) (ec4604_4909_1_491 P e i)

theorem ec4604_4909_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_169 (ec4604_4909_1_503 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_169 (ec4604_4909_1_417 e i) (ec4604_4909_1_503 P e i) (ec4604_4909_1_507 P e i)

theorem ec4604_4909_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_148 (ec4604_4909_1_478 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_148 (ec4604_4909_1_416 P i) (ec4604_4909_1_478 P e i) (ec4604_4909_1_524 P e i)

theorem ec4604_4909_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_159 (ec4604_4909_1_485 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_159 (ec4604_4909_1_401 e i) (ec4604_4909_1_485 P e i) (ec4604_4909_1_525 P e i)

theorem ec4604_4909_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_142 (ec4604_4909_1_471 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_142 (ec4604_4909_1_414 i) (ec4604_4909_1_471 P e i) (ec4604_4909_1_526 P e i)

theorem ec4604_4909_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_151 (ec4604_4909_1_483 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_151 (ec4604_4909_1_18 P) (ec4604_4909_1_483 P e i) (ec4604_4909_1_527 P e i)

theorem ec4604_4909_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_136 (ec4604_4909_1_466 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_136 (ec4604_4909_1_402 i) (ec4604_4909_1_466 P e i) (ec4604_4909_1_528 P e i)

theorem ec4604_4909_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) (ec4604_4909_1_402 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 ec4604_4909_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_488 P e i ec4604_4909_1_136 (ec4604_4909_1_402 i) (ec4604_4909_1_466 P e i) (ec4604_4909_1_528 P e i)

theorem ec4604_4909_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_130 (ec4604_4909_1_464 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_130 (ec4604_4909_1_398 i) (ec4604_4909_1_464 P e i) (ec4604_4909_1_530 P e i)

theorem ec4604_4909_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_147 (ec4604_4909_1_479 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_147 (ec4604_4909_1_404 e i) (ec4604_4909_1_479 P e i) (ec4604_4909_1_529 P e i)

theorem ec4604_4909_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_123 (ec4604_4909_1_458 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_123 (ec4604_4909_1_397 P e) (ec4604_4909_1_458 P e i) (ec4604_4909_1_532 P e i)

theorem ec4604_4909_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_141 (ec4604_4909_1_477 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_141 ec4604_4909_1_144 (ec4604_4909_1_477 P e i) (ec4604_4909_1_533 P e i)

theorem ec4604_4909_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_105 (ec4604_4909_1_456 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_105 (ec4604_4909_1_41 e) (ec4604_4909_1_456 P e i) (ec4604_4909_1_535 P e i)

theorem ec4604_4909_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_135 (ec4604_4909_1_470 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_135 (ec4604_4909_1_408 P i) (ec4604_4909_1_470 P e i) (ec4604_4909_1_536 P e i)

theorem ec4604_4909_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_79 (ec4604_4909_1_451 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_79 (ec4604_4909_1_409 e i) (ec4604_4909_1_451 P i) (ec4604_4909_1_537 P e i)

theorem ec4604_4909_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_43 (ec4604_4909_1_447 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_43 ec4604_4909_1_146 (ec4604_4909_1_447 P i) (ec4604_4909_1_539 P e i)

theorem ec4604_4909_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_124 (ec4604_4909_1_467 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_124 (ec4604_4909_1_25 P) (ec4604_4909_1_467 P e i) (ec4604_4909_1_538 P e i)

theorem ec4604_4909_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_26 (ec4604_4909_1_436 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_26 (ec4604_4909_1_18 P) (ec4604_4909_1_436 P i) (ec4604_4909_1_540 P e i)

theorem ec4604_4909_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_114 (ec4604_4909_1_460 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_114 (ec4604_4909_1_416 P i) (ec4604_4909_1_460 P e i) (ec4604_4909_1_542 P e i)

theorem ec4604_4909_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) ec4604_4909_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 ec4604_4909_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_488 P e i ec4604_4909_1_6 ec4604_4909_1_36 (ec4604_4909_1_428 P i) (ec4604_4909_1_543 P e i)

theorem ec4604_4909_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_6 (ec4604_4909_1_428 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_489 P e i ec4604_4909_1_6 ec4604_4909_1_36 (ec4604_4909_1_428 P i) (ec4604_4909_1_543 P e i)

theorem ec4604_4909_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_4909_1_36) (Nat.mul (nat_lit 1048576) ec4604_4909_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_504 P e i (nat_lit 1048576) (ec4604_4909_1_545 P e i)

theorem ec4604_4909_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_92 (ec4604_4909_1_455 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_92 (ec4604_4909_1_402 i) (ec4604_4909_1_455 P e i) (ec4604_4909_1_544 P e i)

theorem ec4604_4909_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_85 (ec4604_4909_1_452 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_85 (ec4604_4909_1_398 i) (ec4604_4909_1_452 P e i) (ec4604_4909_1_548 P e i)

theorem ec4604_4909_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (ec4604_4909_1_398 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 ec4604_4909_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_510 P e i ec4604_4909_1_85 (ec4604_4909_1_398 i) (ec4604_4909_1_452 P e i) (ec4604_4909_1_548 P e i)

theorem ec4604_4909_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_52 (ec4604_4909_1_449 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_52 (ec4604_4909_1_397 P e) (ec4604_4909_1_449 P e i) (ec4604_4909_1_549 P e i)

theorem ec4604_4909_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (ec4604_4909_1_397 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 ec4604_4909_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_510 P e i ec4604_4909_1_52 (ec4604_4909_1_397 P e) (ec4604_4909_1_449 P e i) (ec4604_4909_1_549 P e i)

theorem ec4604_4909_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_30 (ec4604_4909_1_423 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_30 (ec4604_4909_1_406 e i) (ec4604_4909_1_423 P i) (ec4604_4909_1_551 P e i)

theorem ec4604_4909_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_1 ec4604_4909_1_109 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_509 P e i ec4604_4909_1_1 (ec4604_4909_1_410 P i) ec4604_4909_1_109 (ec4604_4909_1_554 P e i)

theorem ec4604_4909_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) ec4604_4909_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_510 P e i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070592729506360689228317722056)) (ec4604_4909_1_555 P e i)

theorem ec4604_4909_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_4909_1_36) (Nat.mul (nat_lit 1048576) ec4604_4909_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_523 P e i (nat_lit 1048576) (ec4604_4909_1_556 P e i)

theorem ec4604_4909_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add ec4604_4909_1_333 ec4604_4909_1_349) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_516 P e i ec4604_4909_1_333 ec4604_4909_1_349 Bool.true Bool.false (ec4604_4909_1_522 P e i ec4604_4909_1_329 Bool.true (nat_lit 1048573) (ec4604_4909_1_521 P e i (ec4604_4909_1_411 i) (ec4604_4909_1_403 i) ec4604_4909_1_229 ec4604_4909_1_284 (ec4604_4909_1_512 P e i (ec4604_4909_1_402 i) ec4604_4909_1_221 (nat_lit 65536) (ec4604_4909_1_508 P e i ec4604_4909_1_92 (ec4604_4909_1_402 i) (ec4604_4909_1_455 P e i) (ec4604_4909_1_544 P e i))) (ec4604_4909_1_520 P e i (ec4604_4909_1_398 i) ec4604_4909_1_68 ec4604_4909_1_216 ec4604_4909_1_194 (ec4604_4909_1_550 P e i) (ec4604_4909_1_557 P e i)) (ec4604_4909_1_476 P e i genericMarker))) (ec4604_4909_1_522 P e i ec4604_4909_1_348 Bool.false (nat_lit 1048575) (ec4604_4909_1_517 P e i (ec4604_4909_1_407 P i) (ec4604_4909_1_408 P i) ec4604_4909_1_310 ec4604_4909_1_241 (ec4604_4909_1_518 P e i (ec4604_4909_1_398 i) (ec4604_4909_1_18 P) ec4604_4909_1_217 ec4604_4909_1_258 (ec4604_4909_1_508 P e i ec4604_4909_1_85 (ec4604_4909_1_398 i) (ec4604_4909_1_452 P e i) (ec4604_4909_1_548 P e i)) (ec4604_4909_1_508 P e i ec4604_4909_1_151 (ec4604_4909_1_18 P) (ec4604_4909_1_483 P e i) (ec4604_4909_1_527 P e i))) (ec4604_4909_1_510 P e i ec4604_4909_1_135 (ec4604_4909_1_408 P i) (ec4604_4909_1_470 P e i) (ec4604_4909_1_536 P e i)) (ec4604_4909_1_472 P e i genericMarker)))

theorem ec4604_4909_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add ec4604_4909_1_336 ec4604_4909_1_360) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_496 P e i ec4604_4909_1_336 ec4604_4909_1_360 Bool.true Bool.true (ec4604_4909_1_498 P e i ec4604_4909_1_331 Bool.true (nat_lit 1717986918399) (ec4604_4909_1_492 P e i (ec4604_4909_1_411 i) (ec4604_4909_1_403 i) ec4604_4909_1_239 ec4604_4909_1_283 (ec4604_4909_1_493 P e i (ec4604_4909_1_402 i) ec4604_4909_1_226 (nat_lit 65536) (ec4604_4909_1_490 P e i ec4604_4909_1_136 (ec4604_4909_1_402 i) (ec4604_4909_1_466 P e i) (ec4604_4909_1_528 P e i))) (ec4604_4909_1_497 P e i (ec4604_4909_1_398 i) ec4604_4909_1_68 ec4604_4909_1_222 ec4604_4909_1_185 (ec4604_4909_1_488 P e i ec4604_4909_1_130 (ec4604_4909_1_398 i) (ec4604_4909_1_464 P e i) (ec4604_4909_1_530 P e i)) (ec4604_4909_1_547 P e i)) (ec4604_4909_1_476 P e i genericMarker))) (ec4604_4909_1_496 P e i ec4604_4909_1_340 ec4604_4909_1_316 Bool.true Bool.false (ec4604_4909_1_498 P e i ec4604_4909_1_338 Bool.true (nat_lit 74) (ec4604_4909_1_492 P e i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_4909_1_414 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_402 i) ec4604_4909_1_68) ec4604_4909_1_243 ec4604_4909_1_288 (ec4604_4909_1_493 P e i (ec4604_4909_1_414 i) ec4604_4909_1_234 (nat_lit 65536) (ec4604_4909_1_490 P e i ec4604_4909_1_142 (ec4604_4909_1_414 i) (ec4604_4909_1_471 P e i) (ec4604_4909_1_526 P e i))) (ec4604_4909_1_497 P e i (ec4604_4909_1_402 i) ec4604_4909_1_68 ec4604_4909_1_228 ec4604_4909_1_185 (ec4604_4909_1_531 P e i) (ec4604_4909_1_547 P e i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_4909_1_402 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_402 i) (ec4604_4909_1_475 P e i genericMarker))))) (ec4604_4909_1_498 P e i ec4604_4909_1_313 Bool.false (nat_lit 1717986918399) (ec4604_4909_1_495 P e i (ec4604_4909_1_407 P i) (ec4604_4909_1_408 P i) ec4604_4909_1_285 ec4604_4909_1_168 (ec4604_4909_1_494 P e i (ec4604_4909_1_398 i) (ec4604_4909_1_18 P) ec4604_4909_1_223 ec4604_4909_1_187 (ec4604_4909_1_490 P e i ec4604_4909_1_130 (ec4604_4909_1_398 i) (ec4604_4909_1_464 P e i) (ec4604_4909_1_530 P e i)) (ec4604_4909_1_490 P e i ec4604_4909_1_26 (ec4604_4909_1_18 P) (ec4604_4909_1_436 P i) (ec4604_4909_1_540 P e i))) (ec4604_4909_1_488 P e i (nat_lit 1) (ec4604_4909_1_408 P i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307548208595695849135857897766912000)) (ec4604_4909_1_546 P e i)) (ec4604_4909_1_472 P e i genericMarker))))

theorem ec4604_4909_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) ec4604_4909_1_375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add ec4604_4909_1_369 ec4604_4909_1_375) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_496 P e i ec4604_4909_1_369 ec4604_4909_1_375 Bool.true Bool.true (ec4604_4909_1_559 P e i genericMarker)

theorem ec4604_4909_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add ec4604_4909_1_308 ec4604_4909_1_365) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_516 P e i ec4604_4909_1_308 ec4604_4909_1_365 Bool.false Bool.true (ec4604_4909_1_519 P e i (ec4604_4909_1_50 P) (ec4604_4909_1_397 P e) ec4604_4909_1_263 ec4604_4909_1_214 (ec4604_4909_1_512 P e i (ec4604_4909_1_32 P) ec4604_4909_1_257 (nat_lit 1048576) (ec4604_4909_1_515 P e i (ec4604_4909_1_18 P) ec4604_4909_1_257 (ec4604_4909_1_510 P e i ec4604_4909_1_151 (ec4604_4909_1_18 P) (ec4604_4909_1_483 P e i) (ec4604_4909_1_527 P e i)))) (ec4604_4909_1_552 P e i) (ec4604_4909_1_389 P e)) (ec4604_4909_1_558 P e i genericMarker)

theorem ec4604_4909_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add ec4604_4909_1_359 ec4604_4909_1_355) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_516 P e i ec4604_4909_1_359 ec4604_4909_1_355 Bool.false Bool.false (ec4604_4909_1_516 P e i ec4604_4909_1_346 ec4604_4909_1_305 Bool.false Bool.false (ec4604_4909_1_522 P e i ec4604_4909_1_344 Bool.false (nat_lit 31) (ec4604_4909_1_514 P e i (ec4604_4909_1_406 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_4909_1_144 (ec4604_4909_1_404 e i)) ec4604_4909_1_203 ec4604_4909_1_315 (ec4604_4909_1_508 P e i ec4604_4909_1_30 (ec4604_4909_1_406 e i) (ec4604_4909_1_423 P i) (ec4604_4909_1_551 P e i)) (ec4604_4909_1_520 P e i ec4604_4909_1_144 (ec4604_4909_1_404 e i) ec4604_4909_1_249 ec4604_4909_1_251 (ec4604_4909_1_510 P e i ec4604_4909_1_141 ec4604_4909_1_144 (ec4604_4909_1_477 P e i) (ec4604_4909_1_533 P e i)) (ec4604_4909_1_510 P e i ec4604_4909_1_147 (ec4604_4909_1_404 e i) (ec4604_4909_1_479 P e i) (ec4604_4909_1_529 P e i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec4604_4909_1_144 (ec4604_4909_1_404 e i)))) (ec4604_4909_1_522 P e i ec4604_4909_1_302 Bool.false (nat_lit 31) (ec4604_4909_1_514 P e i ec4604_4909_1_144 ec4604_4909_1_69 ec4604_4909_1_248 ec4604_4909_1_191 (ec4604_4909_1_508 P e i ec4604_4909_1_141 ec4604_4909_1_144 (ec4604_4909_1_477 P e i) (ec4604_4909_1_533 P e i)) (ec4604_4909_1_523 P e i (nat_lit 16) (ec4604_4909_1_556 P e i)) ec4604_4909_1_186))) (ec4604_4909_1_516 P e i ec4604_4909_1_327 ec4604_4909_1_303 Bool.false Bool.false (ec4604_4909_1_522 P e i ec4604_4909_1_326 Bool.false (nat_lit 31) (ec4604_4909_1_514 P e i (ec4604_4909_1_404 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec4604_4909_1_401 e i)) ec4604_4909_1_254 ec4604_4909_1_271 (ec4604_4909_1_508 P e i ec4604_4909_1_147 (ec4604_4909_1_404 e i) (ec4604_4909_1_479 P e i) (ec4604_4909_1_529 P e i)) (ec4604_4909_1_513 P e i (ec4604_4909_1_401 e i) ec4604_4909_1_265 (nat_lit 8) (ec4604_4909_1_510 P e i ec4604_4909_1_159 (ec4604_4909_1_401 e i) (ec4604_4909_1_485 P e i) (ec4604_4909_1_525 P e i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_4909_1_404 e i) (ec4604_4909_1_401 e i) Bool.false (nat_lit 8) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4604_4909_1_143 (ec4604_4909_1_401 e i) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))))) (ec4604_4909_1_519 P e i (ec4604_4909_1_57 P) (ec4604_4909_1_397 P e) ec4604_4909_1_246 ec4604_4909_1_214 (ec4604_4909_1_512 P e i (ec4604_4909_1_42 P) ec4604_4909_1_236 (nat_lit 1048576) (ec4604_4909_1_515 P e i (ec4604_4909_1_25 P) ec4604_4909_1_236 (ec4604_4909_1_510 P e i ec4604_4909_1_124 (ec4604_4909_1_25 P) (ec4604_4909_1_467 P e i) (ec4604_4909_1_538 P e i)))) (ec4604_4909_1_552 P e i) (ec4604_4909_1_385 P e)))

theorem ec4604_4909_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) ec4604_4909_1_376 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add ec4604_4909_1_370 ec4604_4909_1_376) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_516 P e i ec4604_4909_1_370 ec4604_4909_1_376 Bool.true Bool.true (ec4604_4909_1_561 P e i genericMarker)

@[reducible] noncomputable def ec4604_5047_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_97

@[reducible] noncomputable def ec4604_5047_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_97

@[reducible] noncomputable def ec4604_5047_1_100 :
    Nat :=
  ec4604_5047_1_98 (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_104 :
    Nat :=
  ec4604_5047_1_99 (nat_lit 1)

theorem ec4604_5047_1_107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_5047_1_101 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec4604_5047_1_101 P)).1

@[reducible] noncomputable def ec4604_5047_1_108 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_104

@[reducible] noncomputable def ec4604_5047_1_110 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_5

@[reducible] noncomputable def ec4604_5047_1_112 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_5

@[reducible] noncomputable def ec4604_5047_1_114 :
    Nat :=
  Nat.mul (nat_lit 69) ec4604_5047_1_100

@[reducible] noncomputable def ec4604_5047_1_115 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_5047_1_104

@[reducible] noncomputable def ec4604_5047_1_117 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_5047_1_110

@[reducible] noncomputable def ec4604_5047_1_120 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_25

@[reducible] noncomputable def ec4604_5047_1_123 :
    Nat :=
  Nat.mul (nat_lit 594) ec4604_5047_1_112

@[reducible] noncomputable def ec4604_5047_1_124 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_25

@[reducible] noncomputable def ec4604_5047_1_128 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 596316870831432397172335)) ec4604_5047_1_115

@[reducible] noncomputable def ec4604_5047_1_130 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_40

@[reducible] noncomputable def ec4604_5047_1_134 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_40

@[reducible] noncomputable def ec4604_5047_1_141 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_50

@[reducible] noncomputable def ec4604_5047_1_142 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_50

@[reducible] noncomputable def ec4604_5047_1_147 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_56

@[reducible] noncomputable def ec4604_5047_1_148 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_56

@[reducible] noncomputable def ec4604_5047_1_149 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_63

@[reducible] noncomputable def ec4604_5047_1_150 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_63

@[reducible] noncomputable def ec4604_5047_1_151 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_148

@[reducible] noncomputable def ec4604_5047_1_152 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_66

@[reducible] noncomputable def ec4604_5047_1_153 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_66

@[reducible] noncomputable def ec4604_5047_1_155 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_149

@[reducible] noncomputable def ec4604_5047_1_157 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_153

@[reducible] noncomputable def ec4604_5047_1_158 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_67

@[reducible] noncomputable def ec4604_5047_1_159 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_67

@[reducible] noncomputable def ec4604_5047_1_161 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_71

@[reducible] noncomputable def ec4604_5047_1_163 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_159

@[reducible] noncomputable def ec4604_5047_1_164 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_71

@[reducible] noncomputable def ec4604_5047_1_166 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_75

@[reducible] noncomputable def ec4604_5047_1_167 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_75

@[reducible] noncomputable def ec4604_5047_1_171 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_85

@[reducible] noncomputable def ec4604_5047_1_173 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_85

@[reducible] noncomputable def ec4604_5047_1_174 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_166

@[reducible] noncomputable def ec4604_5047_1_176 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_87

@[reducible] noncomputable def ec4604_5047_1_177 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_87

@[reducible] noncomputable def ec4604_5047_1_179 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_173

@[reducible] noncomputable def ec4604_5047_1_181 :
    Nat :=
  Nat.mul (nat_lit 5) ec4604_5047_1_176

@[reducible] noncomputable def ec4604_5047_1_182 :
    Nat :=
  ec4604_5047_1_98 ec4604_5047_1_91

@[reducible] noncomputable def ec4604_5047_1_183 :
    Nat :=
  ec4604_5047_1_99 ec4604_5047_1_91

@[reducible] noncomputable def ec4604_5047_1_185 :
    Nat :=
  Nat.mul (nat_lit 256) ec4604_5047_1_183

theorem ec4604_5047_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_5047_1_184 P) → @LE.le.{0} Real Real.instLE y (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec4604_5047_1_184 P)

theorem ec4604_5047_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_5047_1_184 P) (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec4604_5047_1_184 P)

theorem ec4604_5047_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_5047_1_184 P) → @LE.le.{0} Real Real.instLE x (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec4604_5047_1_184 P)

theorem ec4604_5047_1_193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec4604_5047_1_184 P)

theorem ec4604_5047_1_194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec4604_5047_1_184 P) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec4604_5047_1_184 P)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec4604_5047_1_184 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec4604_5047_1_184 P) (nat_lit 1048576)

theorem ec4604_5047_1_195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_184 P) → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_184 P) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_184 P)

theorem ec4604_5047_1_197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) n x → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_184 P) x :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec4604_5047_1_184 P)

@[reducible] noncomputable def ec4604_5047_1_199 :
    Nat :=
  Nat.add ec4604_5047_1_124 ec4604_5047_1_104

@[reducible] noncomputable def ec4604_5047_1_202 :
    Nat :=
  Nat.add ec4604_5047_1_120 ec4604_5047_1_108

@[reducible] noncomputable def ec4604_5047_1_203 :
    Nat :=
  Nat.add ec4604_5047_1_114 ec4604_5047_1_117

@[reducible] noncomputable def ec4604_5047_1_204 :
    Nat :=
  ec4604_5047_1_1 ec4604_5047_1_199

@[reducible] noncomputable def ec4604_5047_1_205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8642299598532921094143)) ec4604_5047_1_203

@[reducible] noncomputable def ec4604_5047_1_206 :
    Nat :=
  Nat.add ec4604_5047_1_142 ec4604_5047_1_108

@[reducible] noncomputable def ec4604_5047_1_208 :
    Nat :=
  Nat.add ec4604_5047_1_147 ec4604_5047_1_108

@[reducible] noncomputable def ec4604_5047_1_210 :
    Nat :=
  Nat.add ec4604_5047_1_130 ec4604_5047_1_150

theorem ec4604_5047_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_15 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_39 (ec4604_5047_1_209 P)

theorem ec4604_5047_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P) ec4604_5047_1_15 (ec4604_5047_1_209 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_42 (ec4604_5047_1_209 P)

theorem ec4604_5047_1_214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_15 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_37 (ec4604_5047_1_209 P)

@[reducible] noncomputable def ec4604_5047_1_215 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990684262399)) ec4604_5047_1_210

@[reducible] noncomputable def ec4604_5047_1_216 :
    Nat :=
  Nat.add ec4604_5047_1_163 ec4604_5047_1_134

@[reducible] noncomputable def ec4604_5047_1_219 :
    Nat :=
  Nat.add ec4604_5047_1_112 ec4604_5047_1_177

@[reducible] noncomputable def ec4604_5047_1_222 :
    Nat :=
  ec4604_5047_1_0 ec4604_5047_1_216

@[reducible] noncomputable def ec4604_5047_1_223 :
    Nat :=
  Nat.add ec4604_5047_1_141 ec4604_5047_1_167

@[reducible] noncomputable def ec4604_5047_1_224 :
    Nat :=
  Nat.add ec4604_5047_1_174 ec4604_5047_1_134

@[reducible] noncomputable def ec4604_5047_1_226 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 590295810358705389567999)) ec4604_5047_1_219

@[reducible] noncomputable def ec4604_5047_1_227 :
    Nat :=
  Nat.add ec4604_5047_1_179 ec4604_5047_1_134

@[reducible] noncomputable def ec4604_5047_1_230 :
    Nat :=
  ec4604_5047_1_0 ec4604_5047_1_224

@[reducible] noncomputable def ec4604_5047_1_231 :
    Nat :=
  Nat.add ec4604_5047_1_123 ec4604_5047_1_185

@[reducible] noncomputable def ec4604_5047_1_232 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990684262349)) ec4604_5047_1_227

@[reducible] noncomputable def ec4604_5047_1_233 :
    Nat :=
  Nat.add ec4604_5047_1_158 ec4604_5047_1_161

@[reducible] noncomputable def ec4604_5047_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 461168601842738585599)) ec4604_5047_1_231

@[reducible] noncomputable def ec4604_5047_1_237 :
    Nat :=
  Nat.add ec4604_5047_1_128 ec4604_5047_1_205

@[reducible] noncomputable def ec4604_5047_1_240 :
    Nat :=
  Nat.add ec4604_5047_1_181 ec4604_5047_1_182

@[reducible] noncomputable def ec4604_5047_1_241 :
    Nat :=
  Nat.add ec4604_5047_1_151 ec4604_5047_1_206

@[reducible] noncomputable def ec4604_5047_1_242 :
    Nat :=
  Nat.add ec4604_5047_1_157 ec4604_5047_1_202

@[reducible] noncomputable def ec4604_5047_1_243 :
    Nat :=
  ec4604_5047_1_9 ec4604_5047_1_241

@[reducible] noncomputable def ec4604_5047_1_244 :
    Nat :=
  ec4604_5047_1_1 ec4604_5047_1_242

@[reducible] noncomputable def ec4604_5047_1_245 :
    Nat :=
  Nat.add ec4604_5047_1_155 ec4604_5047_1_208

@[reducible] noncomputable def ec4604_5047_1_246 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399)) ec4604_5047_1_245

@[reducible] noncomputable def ec4604_5047_1_247 :
    Nat :=
  Nat.add ec4604_5047_1_223 ec4604_5047_1_164

@[reducible] noncomputable def ec4604_5047_1_248 :
    Nat :=
  Nat.add ec4604_5047_1_233 ec4604_5047_1_152

@[reducible] noncomputable def ec4604_5047_1_249 :
    Nat :=
  ec4604_5047_1_9 ec4604_5047_1_247

@[reducible] noncomputable def ec4604_5047_1_250 :
    Nat :=
  ec4604_5047_1_9 ec4604_5047_1_248

@[reducible] noncomputable def ec4604_5047_1_253 :
    Nat :=
  Nat.add ec4604_5047_1_240 ec4604_5047_1_171

@[reducible] noncomputable def ec4604_5047_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 118059162071741077913599)) ec4604_5047_1_253

theorem ec4604_5047_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_5047_1_154 P) (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_192 P (ec4604_5047_1_154 P) (ec4604_5047_1_62 P) (ec4604_5047_1_191 P)

theorem ec4604_5047_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_5047_1_62 P) (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_187 P (ec4604_5047_1_154 P) (ec4604_5047_1_62 P) (ec4604_5047_1_191 P)

@[reducible] noncomputable def ec4604_5047_1_258 :
    Nat :=
  Nat.add ec4604_5047_1_204 ec4604_5047_1_237

@[reducible] noncomputable def ec4604_5047_1_260 :
    Nat :=
  Nat.add ec4604_5047_1_222 ec4604_5047_1_230

@[reducible] noncomputable def ec4604_5047_1_261 :
    Nat :=
  Nat.add ec4604_5047_1_226 ec4604_5047_1_234

@[reducible] noncomputable def ec4604_5047_1_262 :
    Nat :=
  Nat.add ec4604_5047_1_232 ec4604_5047_1_243

theorem ec4604_5047_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_209 P) ec4604_5047_1_7 ec4604_5047_1_55 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_41 (ec4604_5047_1_209 P) ec4604_5047_1_7 (ec4604_5047_1_184 P) ec4604_5047_1_55 (ec4604_5047_1_213 P)

@[reducible] noncomputable def ec4604_5047_1_264 :
    Nat :=
  Nat.add ec4604_5047_1_215 ec4604_5047_1_255

@[reducible] noncomputable def ec4604_5047_1_266 :
    Nat :=
  Nat.add ec4604_5047_1_250 ec4604_5047_1_244

@[reducible] noncomputable def ec4604_5047_1_267 :
    Nat :=
  Nat.add ec4604_5047_1_246 ec4604_5047_1_249

@[reducible] noncomputable def ec4604_5047_1_270 :
    Nat :=
  Nat.add ec4604_5047_1_260 ec4604_5047_1_262

@[reducible] noncomputable def ec4604_5047_1_272 :
    Nat :=
  Nat.add ec4604_5047_1_264 ec4604_5047_1_261

@[reducible] noncomputable def ec4604_5047_1_273 :
    Nat :=
  Nat.add ec4604_5047_1_267 ec4604_5047_1_266

@[reducible] noncomputable def ec4604_5047_1_274 :
    Nat :=
  Nat.add ec4604_5047_1_258 ec4604_5047_1_272

@[reducible] noncomputable def ec4604_5047_1_275 :
    Nat :=
  Nat.add ec4604_5047_1_270 ec4604_5047_1_273

theorem ec4604_5047_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_184 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_184 P) (ec4604_5047_1_35 (ec4604_5047_1_209 P) ec4604_5047_1_105 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_184 P) (nat_lit 0) ec4604_5047_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_5047_1_212 P)) (ec4604_5047_1_214 P ec4604_5047_1_7 (ec4604_5047_1_184 P) ec4604_5047_1_55 (ec4604_5047_1_213 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_5047_1_212 P) ec4604_5047_1_60 ec4604_5047_1_69 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_5047_1_212 P) ec4604_5047_1_49 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_5047_1_212 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_5047_1_31 (nat_lit 0) ec4604_5047_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_5047_1_212 P)) (ec4604_5047_1_211 P (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_5047_1_263 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_5047_1_212 P) ec4604_5047_1_45 (ec4604_5047_1_184 P) ec4604_5047_1_52 ec4604_5047_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_5047_1_212 P) ec4604_5047_1_31 ec4604_5047_1_36 (nat_lit 1048576) (ec4604_5047_1_214 P (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_5047_1_263 P))) (ec4604_5047_1_211 P ec4604_5047_1_7 (ec4604_5047_1_184 P) ec4604_5047_1_55 (ec4604_5047_1_213 P)) (ec4604_5047_1_194 P ec4604_5047_1_31 (ec4604_5047_1_192 P ec4604_5047_1_46 (ec4604_5047_1_127 P) (ec4604_5047_1_256 P))).1)))

theorem ec4604_5047_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec4604_5047_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_5047_1_285 P i).2.2.2.2

theorem ec4604_5047_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_5047_1_287 P i).2.2.2.2

theorem ec4604_5047_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_106 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_283 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_106 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_283 P i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)

theorem ec4604_5047_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_106 P) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_106 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_283 P i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_283 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_106 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_283 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_106 P) (ec4604_5047_1_283 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_106 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_283 P i)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ (ec4604_5047_1_296 P i).2.2.2.2

theorem ec4604_5047_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (ec4604_5047_1_4 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ @id.{0} (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (ec4604_5047_1_4 i)) (@ec4604_5047_1_23 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_207 P) i (ec4604_5047_1_278 P i genericMarker).2)

theorem ec4604_5047_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_193 P (nat_lit 2) (ec4604_5047_1_4 i) (ec4604_5047_1_305 P i genericMarker)

theorem ec4604_5047_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_279 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_193 P (nat_lit 1) (ec4604_5047_1_279 i) (ec4604_5047_1_307 P i genericMarker)

theorem ec4604_5047_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_280 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_140 P (nat_lit 1) (ec4604_5047_1_280 i) (ec4604_5047_1_306 P i genericMarker)

theorem ec4604_5047_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ (ec4604_5047_1_287 P i).1 (ec4604_5047_1_195 P (ec4604_5047_1_4 i) (ec4604_5047_1_277 P) (ec4604_5047_1_197 P (nat_lit 3) (ec4604_5047_1_4 i) (ec4604_5047_1_305 P i genericMarker))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P)

theorem ec4604_5047_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)

theorem ec4604_5047_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)

theorem ec4604_5047_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_5047_1_321 P i)

theorem ec4604_5047_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_97 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)

theorem ec4604_5047_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_97 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)

theorem ec4604_5047_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_97 (ec4604_5047_1_335 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)

theorem ec4604_5047_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)

theorem ec4604_5047_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_5047_1_336 P i)

theorem ec4604_5047_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_91 (ec4604_5047_1_334 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_91 ec4604_5047_1_11 (ec4604_5047_1_334 P i) (ec4604_5047_1_339 P i)

theorem ec4604_5047_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_87 (ec4604_5047_1_333 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_87 ec4604_5047_1_10 (ec4604_5047_1_333 P i) (ec4604_5047_1_352 P i)

theorem ec4604_5047_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_85 (ec4604_5047_1_332 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_85 ec4604_5047_1_12 (ec4604_5047_1_332 P i) (ec4604_5047_1_355 P i)

theorem ec4604_5047_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_38 (ec4604_5047_1_297 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_38 (ec4604_5047_1_132 P) (ec4604_5047_1_297 P i) (ec4604_5047_1_357 P i)

theorem ec4604_5047_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) (ec4604_5047_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 ec4604_5047_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_319 P i ec4604_5047_1_38 (ec4604_5047_1_132 P) (ec4604_5047_1_297 P i) (ec4604_5047_1_357 P i)

theorem ec4604_5047_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_22 ec4604_5047_1_121 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_22 (ec4604_5047_1_283 P i) ec4604_5047_1_121 (ec4604_5047_1_359 P i)

theorem ec4604_5047_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) ec4604_5047_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 ec4604_5047_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_319 P i ec4604_5047_1_2 ec4604_5047_1_72 ec4604_5047_1_59 (ec4604_5047_1_361 P i)

theorem ec4604_5047_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_2 ec4604_5047_1_59 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_2 ec4604_5047_1_72 ec4604_5047_1_59 (ec4604_5047_1_361 P i)

theorem ec4604_5047_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_75 (ec4604_5047_1_331 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_75 (ec4604_5047_1_14 P) (ec4604_5047_1_331 P i) (ec4604_5047_1_358 P i)

theorem ec4604_5047_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) ec4604_5047_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_319 P i (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56668433823507639435200)) (ec4604_5047_1_363 P i)

theorem ec4604_5047_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_31) (Nat.mul (nat_lit 1048576) ec4604_5047_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_5047_1_321 P i) ec4604_5047_1_31 ec4604_5047_1_77 (nat_lit 1048576) (ec4604_5047_1_365 P i)

theorem ec4604_5047_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_71 (ec4604_5047_1_326 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_71 (ec4604_5047_1_289 P i) (ec4604_5047_1_326 P i) (ec4604_5047_1_364 P i)

theorem ec4604_5047_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_67 (ec4604_5047_1_316 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_67 (ec4604_5047_1_116 P) (ec4604_5047_1_316 P i) (ec4604_5047_1_367 P i)

theorem ec4604_5047_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_66 (ec4604_5047_1_313 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_66 (ec4604_5047_1_295 P i) (ec4604_5047_1_313 P i) (ec4604_5047_1_368 P i)

theorem ec4604_5047_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_63 (ec4604_5047_1_309 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_63 (ec4604_5047_1_294 i) (ec4604_5047_1_309 P i) (ec4604_5047_1_369 P i)

theorem ec4604_5047_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_56 (ec4604_5047_1_303 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_56 (ec4604_5047_1_286 i) (ec4604_5047_1_303 P i) (ec4604_5047_1_370 P i)

theorem ec4604_5047_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_50 (ec4604_5047_1_301 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_50 (ec4604_5047_1_279 i) (ec4604_5047_1_301 P i) (ec4604_5047_1_371 P i)

theorem ec4604_5047_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) (ec4604_5047_1_184 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_97 ec4604_5047_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_338 P i ec4604_5047_1_40 (ec4604_5047_1_184 P) (ec4604_5047_1_298 P i) (ec4604_5047_1_372 P i)

theorem ec4604_5047_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_40 (ec4604_5047_1_298 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_40 (ec4604_5047_1_184 P) (ec4604_5047_1_298 P i) (ec4604_5047_1_372 P i)

theorem ec4604_5047_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_25 ec4604_5047_1_129 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_25 (ec4604_5047_1_290 P i) ec4604_5047_1_129 (ec4604_5047_1_374 P i)

theorem ec4604_5047_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_5047_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_97 ec4604_5047_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_337 P i ec4604_5047_1_5 ec4604_5047_1_78 ec4604_5047_1_57 (ec4604_5047_1_375 P i)

theorem ec4604_5047_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) ec4604_5047_1_5 ec4604_5047_1_57 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_340 P i ec4604_5047_1_5 ec4604_5047_1_78 ec4604_5047_1_57 (ec4604_5047_1_375 P i)

theorem ec4604_5047_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) ec4604_5047_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_97 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_338 P i (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9147851967343802787284544)) (ec4604_5047_1_377 P i)

theorem ec4604_5047_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_31) (Nat.mul (nat_lit 1048576) ec4604_5047_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_342 P i ec4604_5047_1_31 ec4604_5047_1_104 (nat_lit 1048576) (ec4604_5047_1_378 P i)

theorem ec4604_5047_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add ec4604_5047_1_264 ec4604_5047_1_261) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_349 P i ec4604_5047_1_264 ec4604_5047_1_261 Bool.true Bool.false (ec4604_5047_1_349 P i ec4604_5047_1_215 ec4604_5047_1_255 Bool.true Bool.false (ec4604_5047_1_344 P i ec4604_5047_1_210 Bool.true (nat_lit 112589990684262399) (ec4604_5047_1_345 P i (ec4604_5047_1_184 P) (ec4604_5047_1_294 i) ec4604_5047_1_130 ec4604_5047_1_150 (ec4604_5047_1_337 P i ec4604_5047_1_40 (ec4604_5047_1_184 P) (ec4604_5047_1_298 P i) (ec4604_5047_1_372 P i)) (ec4604_5047_1_338 P i ec4604_5047_1_63 (ec4604_5047_1_294 i) (ec4604_5047_1_309 P i) (ec4604_5047_1_369 P i)) (ec4604_5047_1_197 P (nat_lit 0) (ec4604_5047_1_294 i) (ec4604_5047_1_193 P (nat_lit 0) (ec4604_5047_1_286 i) (ec4604_5047_1_310 P i genericMarker))))) (ec4604_5047_1_344 P i ec4604_5047_1_253 Bool.false (nat_lit 118059162071741077913599) (ec4604_5047_1_346 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_5047_1_28 ec4604_5047_1_11) ec4604_5047_1_12 ec4604_5047_1_240 ec4604_5047_1_171 (ec4604_5047_1_348 P i ec4604_5047_1_28 ec4604_5047_1_11 ec4604_5047_1_181 ec4604_5047_1_182 (ec4604_5047_1_347 P i ec4604_5047_1_10 ec4604_5047_1_176 (nat_lit 5) (ec4604_5047_1_337 P i ec4604_5047_1_87 ec4604_5047_1_10 (ec4604_5047_1_333 P i) (ec4604_5047_1_352 P i))) (ec4604_5047_1_337 P i ec4604_5047_1_91 ec4604_5047_1_11 (ec4604_5047_1_334 P i) (ec4604_5047_1_339 P i))) (ec4604_5047_1_338 P i ec4604_5047_1_85 ec4604_5047_1_12 (ec4604_5047_1_332 P i) (ec4604_5047_1_355 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 160) (nat_lit 5) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))))) (ec4604_5047_1_349 P i ec4604_5047_1_226 ec4604_5047_1_234 Bool.false Bool.false (ec4604_5047_1_344 P i ec4604_5047_1_219 Bool.false (nat_lit 590295810358705389567999) (ec4604_5047_1_346 P i ec4604_5047_1_78 ec4604_5047_1_10 ec4604_5047_1_112 ec4604_5047_1_177 (ec4604_5047_1_376 P i) (ec4604_5047_1_338 P i ec4604_5047_1_87 ec4604_5047_1_10 (ec4604_5047_1_333 P i) (ec4604_5047_1_352 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec4604_5047_1_344 P i ec4604_5047_1_231 Bool.false (nat_lit 461168601842738585599) (ec4604_5047_1_341 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_5047_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_5047_1_11) ec4604_5047_1_123 ec4604_5047_1_185 (ec4604_5047_1_347 P i ec4604_5047_1_78 ec4604_5047_1_112 (nat_lit 594) (ec4604_5047_1_376 P i)) (ec4604_5047_1_342 P i ec4604_5047_1_11 ec4604_5047_1_183 (nat_lit 256) (ec4604_5047_1_338 P i ec4604_5047_1_91 ec4604_5047_1_11 (ec4604_5047_1_334 P i) (ec4604_5047_1_339 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))

theorem ec4604_5047_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add ec4604_5047_1_260 ec4604_5047_1_262) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_349 P i ec4604_5047_1_260 ec4604_5047_1_262 Bool.false Bool.true (ec4604_5047_1_349 P i ec4604_5047_1_222 ec4604_5047_1_230 Bool.false Bool.false (ec4604_5047_1_344 P i ec4604_5047_1_216 Bool.false (nat_lit 24) (ec4604_5047_1_341 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_5047_1_122 P)) (ec4604_5047_1_184 P) ec4604_5047_1_163 ec4604_5047_1_134 (ec4604_5047_1_347 P i (ec4604_5047_1_122 P) ec4604_5047_1_159 (nat_lit 1048576) (ec4604_5047_1_343 P i (ec4604_5047_1_116 P) ec4604_5047_1_159 (ec4604_5047_1_338 P i ec4604_5047_1_67 (ec4604_5047_1_116 P) (ec4604_5047_1_316 P i) (ec4604_5047_1_367 P i)))) (ec4604_5047_1_373 P i) (ec4604_5047_1_194 P (ec4604_5047_1_116 P) (ec4604_5047_1_187 P ec4604_5047_1_46 (ec4604_5047_1_127 P) (ec4604_5047_1_256 P))).2)) (ec4604_5047_1_344 P i ec4604_5047_1_224 Bool.false (nat_lit 24) (ec4604_5047_1_341 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_5047_1_21 P)) (ec4604_5047_1_184 P) ec4604_5047_1_174 ec4604_5047_1_134 (ec4604_5047_1_347 P i (ec4604_5047_1_21 P) ec4604_5047_1_166 (nat_lit 1048576) (ec4604_5047_1_343 P i (ec4604_5047_1_14 P) ec4604_5047_1_166 (ec4604_5047_1_338 P i ec4604_5047_1_75 (ec4604_5047_1_14 P) (ec4604_5047_1_331 P i) (ec4604_5047_1_358 P i)))) (ec4604_5047_1_373 P i) (ec4604_5047_1_194 P (ec4604_5047_1_14 P) (ec4604_5047_1_192 P (ec4604_5047_1_27 P) ec4604_5047_1_32 (ec4604_5047_1_257 P))).2))) (ec4604_5047_1_349 P i ec4604_5047_1_232 ec4604_5047_1_243 Bool.false Bool.true (ec4604_5047_1_344 P i ec4604_5047_1_227 Bool.false (nat_lit 112589990684262349) (ec4604_5047_1_341 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_12) (ec4604_5047_1_184 P) ec4604_5047_1_179 ec4604_5047_1_134 (ec4604_5047_1_347 P i ec4604_5047_1_12 ec4604_5047_1_173 (nat_lit 1048576) (ec4604_5047_1_337 P i ec4604_5047_1_85 ec4604_5047_1_12 (ec4604_5047_1_332 P i) (ec4604_5047_1_355 P i))) (ec4604_5047_1_373 P i) (ec4604_5047_1_194 P ec4604_5047_1_12 (ec4604_5047_1_187 P (ec4604_5047_1_27 P) ec4604_5047_1_32 (ec4604_5047_1_257 P))).1)) (ec4604_5047_1_344 P i ec4604_5047_1_241 Bool.true (nat_lit 26214399) (ec4604_5047_1_345 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_286 i)) (ec4604_5047_1_281 i ec4604_5047_1_45) ec4604_5047_1_151 ec4604_5047_1_206 (ec4604_5047_1_347 P i (ec4604_5047_1_286 i) ec4604_5047_1_148 (nat_lit 65536) (ec4604_5047_1_337 P i ec4604_5047_1_56 (ec4604_5047_1_286 i) (ec4604_5047_1_303 P i) (ec4604_5047_1_370 P i))) (ec4604_5047_1_350 P i (ec4604_5047_1_279 i) ec4604_5047_1_45 ec4604_5047_1_142 ec4604_5047_1_108 (ec4604_5047_1_338 P i ec4604_5047_1_50 (ec4604_5047_1_279 i) (ec4604_5047_1_301 P i) (ec4604_5047_1_371 P i)) (ec4604_5047_1_379 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_5047_1_279 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_279 i) (ec4604_5047_1_195 P (ec4604_5047_1_279 i) (ec4604_5047_1_277 P) (ec4604_5047_1_197 P (nat_lit 2) (ec4604_5047_1_279 i) (ec4604_5047_1_307 P i genericMarker))))))))

theorem ec4604_5047_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) ec4604_5047_1_273 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add ec4604_5047_1_270 ec4604_5047_1_273) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_349 P i ec4604_5047_1_270 ec4604_5047_1_273 Bool.true Bool.true (ec4604_5047_1_381 P i genericMarker)

theorem ec4604_5047_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_291 P i

theorem ec4604_5047_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_322 P i

theorem ec4604_5047_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_330 P i

theorem ec4604_5047_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_324 P i

theorem ec4604_5047_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_68 (ec4604_5047_1_315 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_351 P i

theorem ec4604_5047_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_31) (Nat.mul (nat_lit 1048576) ec4604_5047_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_366 P i

theorem ec4604_5047_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_328 P i

theorem ec4604_5047_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) ec4604_5047_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 ec4604_5047_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_362 P i

theorem ec4604_5047_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_319 P i

theorem ec4604_5047_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_61 (ec4604_5047_1_308 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_354 P i

theorem ec4604_5047_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)) (ec4604_5047_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70 ec4604_5047_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_360 P i

theorem ec4604_5047_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_329 P i

theorem ec4604_5047_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_325 P i

theorem ec4604_5047_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_64 (ec4604_5047_1_312 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_353 P i

theorem ec4604_5047_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_327 P i

theorem ec4604_5047_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_38 (ec4604_5047_1_297 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_359 P i

theorem ec4604_5047_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_70 (ec4604_5047_1_317 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_318 P i

theorem ec4604_5047_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_321 P i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_321 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_323 P i

theorem ec4604_5047_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_280 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_311 P i genericMarker

theorem ec4604_5047_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → Not (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) (h : Not (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (Nat.add ec4604_5047_1_265 ec4604_5047_1_271) (ec4604_5047_1_387 P i ec4604_5047_1_265 ec4604_5047_1_271 Bool.true Bool.true (ec4604_5047_1_387 P i ec4604_5047_1_228 ec4604_5047_1_252 Bool.true Bool.true (ec4604_5047_1_387 P i ec4604_5047_1_200 ec4604_5047_1_90 Bool.false Bool.true (ec4604_5047_1_405 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_5047_1_19 P)) (ec4604_5047_1_132 P) ec4604_5047_1_146 ec4604_5047_1_93 (ec4604_5047_1_403 P i (ec4604_5047_1_19 P) ec4604_5047_1_135 (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_5047_1_395 P i) (ec4604_5047_1_13 P) ec4604_5047_1_135 (ec4604_5047_1_397 P i ec4604_5047_1_68 (ec4604_5047_1_13 P) (ec4604_5047_1_399 P i) (ec4604_5047_1_407 P i)))) (ec4604_5047_1_401 P i) (ec4604_5047_1_139 P (ec4604_5047_1_13 P) (ec4604_5047_1_138 P ec4604_5047_1_76 (ec4604_5047_1_26 P) (ec4604_5047_1_238 P))).2) (ec4604_5047_1_388 P i ec4604_5047_1_82 Bool.true (nat_lit 9444660907045721997279) (ec4604_5047_1_393 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_5047_1_31 (nat_lit 0) ec4604_5047_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_5047_1_395 P i)) (ec4604_5047_1_365 P i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec4604_5047_1_387 P i ec4604_5047_1_169 ec4604_5047_1_239 Bool.true Bool.true (ec4604_5047_1_388 P i ec4604_5047_1_160 Bool.true (nat_lit 15) (ec4604_5047_1_393 P i (ec4604_5047_1_385 P i) ec4604_5047_1_72 ec4604_5047_1_89 ec4604_5047_1_83 (ec4604_5047_1_386 P i ec4604_5047_1_22 (ec4604_5047_1_385 P i) ec4604_5047_1_121 (ec4604_5047_1_406 P i)) (ec4604_5047_1_394 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec4604_5047_1_72 (ec4604_5047_1_385 P i) h))) (ec4604_5047_1_387 P i ec4604_5047_1_198 ec4604_5047_1_165 Bool.true Bool.false (ec4604_5047_1_388 P i ec4604_5047_1_196 Bool.true (nat_lit 4503599627370495) (ec4604_5047_1_393 P i (ec4604_5047_1_132 P) (ec4604_5047_1_293 i) ec4604_5047_1_92 ec4604_5047_1_109 (ec4604_5047_1_386 P i ec4604_5047_1_38 (ec4604_5047_1_132 P) (ec4604_5047_1_297 P i) (ec4604_5047_1_357 P i)) (ec4604_5047_1_397 P i ec4604_5047_1_61 (ec4604_5047_1_293 i) (ec4604_5047_1_396 P i) (ec4604_5047_1_404 P i)) (ec4604_5047_1_143 P (nat_lit 0) (ec4604_5047_1_293 i) (ec4604_5047_1_140 P (nat_lit 0) (ec4604_5047_1_284 i) (ec4604_5047_1_410 P i genericMarker))))) (ec4604_5047_1_388 P i ec4604_5047_1_156 Bool.false (nat_lit 4722366482869644165103) (ec4604_5047_1_408 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4604_5047_1_31) ec4604_5047_1_72 ec4604_5047_1_81 ec4604_5047_1_83 (ec4604_5047_1_403 P i ec4604_5047_1_31 ec4604_5047_1_79 (nat_lit 2) (ec4604_5047_1_386 P i (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56668433823507639435200)) (ec4604_5047_1_363 P i))) (ec4604_5047_1_394 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4604_5047_1_72 ec4604_5047_1_31 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))) (ec4604_5047_1_387 P i ec4604_5047_1_251 ec4604_5047_1_268 Bool.false Bool.true (ec4604_5047_1_387 P i ec4604_5047_1_180 ec4604_5047_1_236 Bool.false Bool.false (ec4604_5047_1_388 P i ec4604_5047_1_172 Bool.false (nat_lit 4503599627370494) (ec4604_5047_1_405 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_72) (ec4604_5047_1_132 P) ec4604_5047_1_86 ec4604_5047_1_93 (ec4604_5047_1_403 P i ec4604_5047_1_72 ec4604_5047_1_80 (nat_lit 1048576) (ec4604_5047_1_386 P i ec4604_5047_1_2 ec4604_5047_1_72 ec4604_5047_1_59 (ec4604_5047_1_361 P i))) (ec4604_5047_1_401 P i) (ec4604_5047_1_139 P ec4604_5047_1_72 (ec4604_5047_1_136 P ec4604_5047_1_76 (ec4604_5047_1_26 P) (ec4604_5047_1_238 P))).1)) (ec4604_5047_1_388 P i ec4604_5047_1_235 Bool.false (nat_lit 1048575) (ec4604_5047_1_408 P i (ec4604_5047_1_282 i (ec4604_5047_1_13 P)) (ec4604_5047_1_409 P i) ec4604_5047_1_201 ec4604_5047_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_5047_1_395 P i) (ec4604_5047_1_280 i) (ec4604_5047_1_13 P) ec4604_5047_1_96 ec4604_5047_1_133 (ec4604_5047_1_386 P i ec4604_5047_1_47 (ec4604_5047_1_280 i) (ec4604_5047_1_389 P i) (ec4604_5047_1_383 P i)) (ec4604_5047_1_386 P i ec4604_5047_1_68 (ec4604_5047_1_13 P) (ec4604_5047_1_399 P i) (ec4604_5047_1_407 P i))) (ec4604_5047_1_397 P i ec4604_5047_1_64 (ec4604_5047_1_409 P i) (ec4604_5047_1_398 P i) (ec4604_5047_1_391 P i)) ((ec4604_5047_1_384 P i).2.2.2.2.2.2.1 ((ec4604_5047_1_285 P i).1 (ec4604_5047_1_145 P (ec4604_5047_1_4 i) (ec4604_5047_1_276 P) (ec4604_5047_1_143 P (nat_lit 3) (ec4604_5047_1_4 i) (ec4604_5047_1_304 P i genericMarker))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P)))))) (ec4604_5047_1_387 P i ec4604_5047_1_221 ec4604_5047_1_259 Bool.true Bool.true (ec4604_5047_1_388 P i ec4604_5047_1_217 Bool.true (nat_lit 1048575) (ec4604_5047_1_393 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_284 i)) (ec4604_5047_1_282 i ec4604_5047_1_45) ec4604_5047_1_111 ec4604_5047_1_175 (ec4604_5047_1_403 P i (ec4604_5047_1_284 i) ec4604_5047_1_102 (nat_lit 65536) (ec4604_5047_1_386 P i ec4604_5047_1_58 (ec4604_5047_1_284 i) (ec4604_5047_1_390 P i) (ec4604_5047_1_400 P i))) (ec4604_5047_1_402 P i (ec4604_5047_1_280 i) ec4604_5047_1_45 ec4604_5047_1_95 ec4604_5047_1_84 (ec4604_5047_1_397 P i ec4604_5047_1_47 (ec4604_5047_1_280 i) (ec4604_5047_1_389 P i) (ec4604_5047_1_383 P i)) (ec4604_5047_1_392 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec4604_5047_1_280 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_280 i) (ec4604_5047_1_145 P (ec4604_5047_1_280 i) (ec4604_5047_1_276 P) (ec4604_5047_1_143 P (nat_lit 2) (ec4604_5047_1_280 i) (ec4604_5047_1_306 P i genericMarker))))))) (ec4604_5047_1_387 P i ec4604_5047_1_229 ec4604_5047_1_220 Bool.true Bool.true (ec4604_5047_1_388 P i ec4604_5047_1_225 Bool.true (nat_lit 68719476735) (ec4604_5047_1_393 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_293 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_284 i) ec4604_5047_1_45) ec4604_5047_1_118 ec4604_5047_1_178 (ec4604_5047_1_403 P i (ec4604_5047_1_293 i) ec4604_5047_1_113 (nat_lit 65536) (ec4604_5047_1_386 P i ec4604_5047_1_61 (ec4604_5047_1_293 i) (ec4604_5047_1_396 P i) (ec4604_5047_1_404 P i))) (ec4604_5047_1_402 P i (ec4604_5047_1_284 i) ec4604_5047_1_45 ec4604_5047_1_103 ec4604_5047_1_84 (ec4604_5047_1_397 P i ec4604_5047_1_58 (ec4604_5047_1_284 i) (ec4604_5047_1_390 P i) (ec4604_5047_1_400 P i)) (ec4604_5047_1_392 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec4604_5047_1_284 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_284 i) (ec4604_5047_1_145 P (ec4604_5047_1_284 i) (ec4604_5047_1_276 P) (ec4604_5047_1_143 P (nat_lit 1) (ec4604_5047_1_284 i) (ec4604_5047_1_410 P i genericMarker))))))) (ec4604_5047_1_388 P i ec4604_5047_1_218 Bool.true (nat_lit 15) (ec4604_5047_1_393 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_409 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_385 P i) ec4604_5047_1_45) ec4604_5047_1_131 ec4604_5047_1_162 (ec4604_5047_1_403 P i (ec4604_5047_1_409 P i) ec4604_5047_1_119 (nat_lit 65536) (ec4604_5047_1_386 P i ec4604_5047_1_64 (ec4604_5047_1_409 P i) (ec4604_5047_1_398 P i) (ec4604_5047_1_391 P i))) (ec4604_5047_1_402 P i (ec4604_5047_1_385 P i) ec4604_5047_1_45 ec4604_5047_1_88 ec4604_5047_1_84 (ec4604_5047_1_397 P i ec4604_5047_1_22 (ec4604_5047_1_385 P i) ec4604_5047_1_121 (ec4604_5047_1_406 P i)) (ec4604_5047_1_392 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec4604_5047_1_385 P i)).2.1 ((ec4604_5047_1_384 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1 (ec4604_5047_1_33 P))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4604_5047_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → @LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i)) (ec4604_5047_1_411 P i genericMarker)

theorem ec4604_5047_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → @LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i) → And (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i)) (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ @And.intro (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i)) (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i)) (ec4604_5047_1_412 P i genericMarker)

theorem ec4604_5047_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add ec4604_5047_1_267 ec4604_5047_1_266) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_349 P i ec4604_5047_1_267 ec4604_5047_1_266 Bool.true Bool.true (ec4604_5047_1_349 P i ec4604_5047_1_246 ec4604_5047_1_249 Bool.true Bool.false (ec4604_5047_1_344 P i ec4604_5047_1_245 Bool.true (nat_lit 1717986918399) (ec4604_5047_1_345 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_294 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_286 i) ec4604_5047_1_45) ec4604_5047_1_155 ec4604_5047_1_208 (ec4604_5047_1_347 P i (ec4604_5047_1_294 i) ec4604_5047_1_149 (nat_lit 65536) (ec4604_5047_1_337 P i ec4604_5047_1_63 (ec4604_5047_1_294 i) (ec4604_5047_1_309 P i) (ec4604_5047_1_369 P i))) (ec4604_5047_1_350 P i (ec4604_5047_1_286 i) ec4604_5047_1_45 ec4604_5047_1_147 ec4604_5047_1_108 (ec4604_5047_1_338 P i ec4604_5047_1_56 (ec4604_5047_1_286 i) (ec4604_5047_1_303 P i) (ec4604_5047_1_370 P i)) (ec4604_5047_1_379 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_5047_1_286 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_286 i) (ec4604_5047_1_195 P (ec4604_5047_1_286 i) (ec4604_5047_1_277 P) (ec4604_5047_1_197 P (nat_lit 1) (ec4604_5047_1_286 i) (ec4604_5047_1_310 P i genericMarker))))))) (ec4604_5047_1_344 P i ec4604_5047_1_247 Bool.false (nat_lit 26214399) (ec4604_5047_1_346 P i (ec4604_5047_1_281 i (ec4604_5047_1_14 P)) (ec4604_5047_1_289 P i) ec4604_5047_1_223 ec4604_5047_1_164 (ec4604_5047_1_348 P i (ec4604_5047_1_279 i) (ec4604_5047_1_14 P) ec4604_5047_1_141 ec4604_5047_1_167 (ec4604_5047_1_337 P i ec4604_5047_1_50 (ec4604_5047_1_279 i) (ec4604_5047_1_301 P i) (ec4604_5047_1_371 P i)) (ec4604_5047_1_337 P i ec4604_5047_1_75 (ec4604_5047_1_14 P) (ec4604_5047_1_331 P i) (ec4604_5047_1_358 P i))) (ec4604_5047_1_338 P i ec4604_5047_1_71 (ec4604_5047_1_289 P i) (ec4604_5047_1_326 P i) (ec4604_5047_1_364 P i)) ((ec4604_5047_1_292 P i).2.2.2.2.2.2.1 (ec4604_5047_1_314 P i genericMarker))))) (ec4604_5047_1_349 P i ec4604_5047_1_250 ec4604_5047_1_244 Bool.false Bool.true (ec4604_5047_1_344 P i ec4604_5047_1_248 Bool.false (nat_lit 26214399) (ec4604_5047_1_346 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_116 P) (ec4604_5047_1_289 P i)) (ec4604_5047_1_295 P i) ec4604_5047_1_233 ec4604_5047_1_152 (ec4604_5047_1_348 P i (ec4604_5047_1_116 P) (ec4604_5047_1_289 P i) ec4604_5047_1_158 ec4604_5047_1_161 (ec4604_5047_1_337 P i ec4604_5047_1_67 (ec4604_5047_1_116 P) (ec4604_5047_1_316 P i) (ec4604_5047_1_367 P i)) (ec4604_5047_1_337 P i ec4604_5047_1_71 (ec4604_5047_1_289 P i) (ec4604_5047_1_326 P i) (ec4604_5047_1_364 P i))) (ec4604_5047_1_338 P i ec4604_5047_1_66 (ec4604_5047_1_295 P i) (ec4604_5047_1_313 P i) (ec4604_5047_1_368 P i)) ((ec4604_5047_1_299 P i).2.2.2.2.2.2.1 ((ec4604_5047_1_296 P i).1 (ec4604_5047_1_107 P) (ec4604_5047_1_314 P i genericMarker))))) (ec4604_5047_1_344 P i ec4604_5047_1_242 Bool.true (nat_lit 399) (ec4604_5047_1_345 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_5047_1_295 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_290 P i) ec4604_5047_1_45) ec4604_5047_1_157 ec4604_5047_1_202 (ec4604_5047_1_347 P i (ec4604_5047_1_295 P i) ec4604_5047_1_153 (nat_lit 65536) (ec4604_5047_1_337 P i ec4604_5047_1_66 (ec4604_5047_1_295 P i) (ec4604_5047_1_313 P i) (ec4604_5047_1_368 P i))) (ec4604_5047_1_350 P i (ec4604_5047_1_290 P i) ec4604_5047_1_45 ec4604_5047_1_120 ec4604_5047_1_108 (ec4604_5047_1_338 P i ec4604_5047_1_25 (ec4604_5047_1_290 P i) ec4604_5047_1_129 (ec4604_5047_1_374 P i)) (ec4604_5047_1_379 P i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_5047_1_290 P i)).2.1 ((ec4604_5047_1_299 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_106 P) (ec4604_5047_1_107 P)) ((ec4604_5047_1_292 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1 (ec4604_5047_1_33 P)))))))

theorem ec4604_5047_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add ec4604_5047_1_270 ec4604_5047_1_273) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_382 P i genericMarker (ec4604_5047_1_414 P i genericMarker)

theorem ec4604_5047_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_344 P i

theorem ec4604_5047_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) ec4604_5047_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_97 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_378 P i

theorem ec4604_5047_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_5047_1_336 P i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_345 P i

theorem ec4604_5047_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_97 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_337 P i

theorem ec4604_5047_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_5047_1_336 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_349 P i

theorem ec4604_5047_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → Not (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) (h : Not (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i) (Nat.add ec4604_5047_1_274 ec4604_5047_1_275) (ec4604_5047_1_421 P i ec4604_5047_1_274 ec4604_5047_1_275 Bool.true Bool.true (ec4604_5047_1_421 P i ec4604_5047_1_258 ec4604_5047_1_272 Bool.true Bool.true (ec4604_5047_1_421 P i ec4604_5047_1_204 ec4604_5047_1_237 Bool.true Bool.true (ec4604_5047_1_416 P i ec4604_5047_1_199 Bool.true (nat_lit 399) (ec4604_5047_1_418 P i (ec4604_5047_1_419 P i) ec4604_5047_1_31 ec4604_5047_1_124 ec4604_5047_1_104 (ec4604_5047_1_420 P i ec4604_5047_1_25 (ec4604_5047_1_419 P i) ec4604_5047_1_129 (ec4604_5047_1_374 P i)) (ec4604_5047_1_417 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec4604_5047_1_31 (ec4604_5047_1_419 P i) h))) (ec4604_5047_1_421 P i ec4604_5047_1_128 ec4604_5047_1_205 Bool.true Bool.true (ec4604_5047_1_416 P i ec4604_5047_1_115 Bool.true (nat_lit 596316870831432397172335) (ec4604_5047_1_418 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_5047_1_31 (nat_lit 0) ec4604_5047_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_5047_1_336 P i)) (ec4604_5047_1_417 P i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec4604_5047_1_416 P i ec4604_5047_1_203 Bool.true (nat_lit 8642299598532921094143) (ec4604_5047_1_418 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_5047_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_5047_1_78) ec4604_5047_1_114 ec4604_5047_1_117 (ec4604_5047_1_347 P i ec4604_5047_1_31 ec4604_5047_1_100 (nat_lit 69) (ec4604_5047_1_420 P i (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9147851967343802787284544)) (ec4604_5047_1_377 P i))) (ec4604_5047_1_342 P i ec4604_5047_1_78 ec4604_5047_1_110 (nat_lit 100) (ec4604_5047_1_338 P i ec4604_5047_1_5 ec4604_5047_1_78 ec4604_5047_1_57 (ec4604_5047_1_375 P i))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (ec4604_5047_1_380 P i genericMarker)) (ec4604_5047_1_415 P i genericMarker)) (@Eq.refl.{1} Bool Bool.true)

theorem ec4604_5047_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → @LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i)) (ec4604_5047_1_422 P i genericMarker)

theorem ec4604_5047_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → And (@LE.le.{0} Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_283 P i)) (@LE.le.{0} Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_290 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_413 P i genericMarker (ec4604_5047_1_423 P i genericMarker)

@[reducible] noncomputable def ec4604_5047_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_5047_1_44 (ec4604_5047_1_4 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma baseline :
    ∀ᶠ T : ℕ in atTop, 2 ≤ T * P.H ∧ 1 ≤ helperHeight P T := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec4604_5047_1_3 (fun (T : Nat) ↦ And (@LE.le Real Real.instLE ec4604_5047_1_72 (ec4604_5047_1_425 P T)) (@LE.le Real Real.instLE ec4604_5047_1_31 (ec4604_5047_1_144 P (ec4604_5047_1_425 P T)))) (ec4604_5047_1_269 P) (ec4604_5047_1_424 P))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable (g : JetAgreement)

theorem ec26791_1024_1_154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_23)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_1024_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_23) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1024_1_23 (@Eq.refl.{1} Bool Bool.true)).2

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


