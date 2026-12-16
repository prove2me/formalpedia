-- Prove2me | Definitions.hex_c0.hex_b2.Def_OAIQ844VE073
-- name    : OAIQ844VE073
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:15:06.068618+00:00
-- url     : https://prove2.me/theorems/c0b24820-0419-58bf-968b-998820518693
-- title:
--   Definitions bundle OAIQ844VE073 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 187 declarations of OpenAI's Lean: 102 definitions, 3 inductive types or structures, 6 instances and 76 theorems. The definitions and types are `AlgebraicGeometry.Scheme.fieldGeneric`, `AlgebraicGeometry.Scheme.fnLocal`, `AlgebraicGeometry.Scheme.toFnEquiv`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_3657_1_108`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_241`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_242`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_243`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_244`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_245`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_246`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_247`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_248`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_249`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_252`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_253`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_254`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_257`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_258`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_259`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_262`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_263`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_268`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_269`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_270`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_273`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_274`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_275`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_276`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_277`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_278`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_280`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_281`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_282`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_283`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_284`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_285`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_286`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_287`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_288`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec72554_752_1_289` and 65 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ManySortedModel_AlgebraicClosure`, `EffectiveVojta_ManySortedModel_ArithmeticTransfer`, `EffectiveVojta_Transfer_StandardNumberField`, `Transcendence_Deep_CDGASh_Coalgebra`, `Transcendence_Deep_CDGASh_Defs`, `Transcendence_DiffSh_Universal`, `Transcendence_Geo_Cx_Tower`, `Transcendence_Geo_Log_FormsSh`, `Transcendence_Geo_Log_Pole`, `Transcendence_Geo_ModSh_Coact`, `Transcendence_Geo_ModSh_Generates`, `Transcendence_Geo_ModSh_Tensor`, `Transcendence_Geo_Point_Residue`, `Transcendence_Schanuel_TensorPrice_Labels`, `Vojta_Geometry_LineBundle_RationalSections`, `Vojta_Geometry_LineBundle_SectionOperations`, `Vojta_Geometry_Scheme_FunctionField`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE045`, `OAIQ844VE046`, `OAIQ844VE047` and `OAIQ844VE049` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE101`, `OAIQ844VE103`, `OAIQ844VE104`, `OAIQ844VE105`, `OAIQ844VE106`, `OAIQ844VE107` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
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
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_b2.hex_e6.Def_OAIQ844VE043
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_47.hex_f2.Def_OAIQ844VE045
import Definitions.hex_e7.hex_fb.Def_OAIQ844VE046
import Definitions.hex_e6.hex_56.Def_OAIQ844VE047
import Definitions.hex_57.hex_d3.Def_OAIQ844VE049

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_AlgebraicClosure
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic closedness of the interpreted field

A polynomial of positive degree has an internal representative with the same
evaluation. Transfer then gives a root.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open Polynomial
universe u

@[reducible, expose] noncomputable def ec72554_752_1_241.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)))) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ @ec72554_752_1_149.{ec_u} D F ec_h0 (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1))))

@[reducible, expose] noncomputable def ec72554_752_1_242.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1))))) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)))))

@[reducible, expose] noncomputable def ec72554_752_1_243.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ ec72554_752_1_237.{ec_u} D F ec_h0 (ec72554_752_1_239.{ec_u} D F ec_h0)

@[reducible, expose] noncomputable def ec72554_752_1_244.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_147.{ec_u} D F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)))) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ ec72554_752_1_241.{ec_u} D F ec_h0 (ec72554_752_1_223.{ec_u} D F ec_h0)

@[reducible, expose] noncomputable def ec72554_752_1_245.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_227.{ec_u} D F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_234.{ec_u} D F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} D (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} D (ec72554_752_1_100.{ec_u} D F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0], @IsAlgClosed.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1))) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ ec72554_752_1_240.{ec_u} D F ec_h0 (ec72554_752_1_238.{ec_u} D F ec_h0)

@[reducible, expose] noncomputable def ec72554_752_1_246.{ec_u} :
    (D : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} D A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M B :=
  fun (D : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} D M

@[reducible, expose] noncomputable def ec72554_752_1_247.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) ↦ ec72554_752_1_42.{ec_u} D F ec_h0

@[reducible, expose] noncomputable def ec72554_752_1_248.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)) → Semiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Polynomial.semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_249.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_251.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_252.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → MulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_253.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (nat_lit 0) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_254.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → MulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_257.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_258.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_259.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → HAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_262.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (nat_lit 0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (nat_lit 0)

@[reducible, expose] noncomputable def ec72554_752_1_263.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} D M F inst ec_h0 inst_1

@[reducible, expose] noncomputable def ec72554_752_1_268.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_263.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_269.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_270.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → HAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

@[reducible, expose] noncomputable def ec72554_752_1_273.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_262.{ec_u} D F M (ec72554_752_1_253.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} D M F (ec72554_752_1_35.{ec_u} D F ec_h0)))

@[reducible, expose] noncomputable def ec72554_752_1_274.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_249.{ec_u} D F M (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_268.{ec_u} D F ec_h0 M inst inst_1))

@[reducible, expose] noncomputable def ec72554_752_1_275.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} D M F inst (ec72554_752_1_31.{ec_u} D F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} D M F (ec72554_752_1_27.{ec_u} D F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} D M F ec_h0 inst_1))

@[reducible, expose] noncomputable def ec72554_752_1_276.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_269.{ec_u} D F M (ec72554_752_1_258.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{ec_u} D M F (ec72554_752_1_37.{ec_u} D F ec_h0)))

@[reducible, expose] noncomputable def ec72554_752_1_277.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_270.{ec_u} D F M (ec72554_752_1_259.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{ec_u} D M F (ec72554_752_1_36.{ec_u} D F ec_h0)))

@[reducible, expose] noncomputable def ec72554_752_1_278.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_249.{ec_u} D F M (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_280.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → WithBot.{0} Nat :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Polynomial.degree.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_281.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Distrib.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_282.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Polynomial.X.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_283.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)

@[reducible, expose] noncomputable def ec72554_752_1_284.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (q : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ @ec72554_752_1_246.{ec_u} D M F F (@ec72554_752_1_246.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) (ec72554_752_1_13.{ec_u} D F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} D M (ec72554_752_1_46.{ec_u} D F ec_h0) ec72554_752_1_22 (ec72554_752_1_65.{ec_u} D F ec_h0)) q) x

@[reducible, expose] noncomputable def ec72554_752_1_285.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_269.{ec_u} D F M (ec72554_752_1_258.{ec_u} D F M (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_281.{ec_u} D F ec_h0 M inst inst_1)))

@[reducible, expose] noncomputable def ec72554_752_1_286.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → NonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Semiring.toNonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (ec72554_752_1_248.{ec_u} D F M (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1))

@[reducible, expose] noncomputable def ec72554_752_1_287.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @HAdd.hAdd.{0, 0, 0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@instHAdd.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.instAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)))

@[reducible, expose] noncomputable def ec72554_752_1_288.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @HMul.hMul.{0, 0, 0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@instHMul.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.instMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)))

@[reducible, expose] noncomputable def ec72554_752_1_289.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (ec72554_752_1_283.{ec_u} D F ec_h0 M inst inst_1) (ec72554_752_1_286.{ec_u} D F ec_h0 M inst inst_1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (@RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1)) (ec72554_752_1_283.{ec_u} D F ec_h0 M inst inst_1) (ec72554_752_1_286.{ec_u} D F ec_h0 M inst inst_1)) (@Polynomial.C.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1))

@[reducible, expose] noncomputable def ec72554_752_1_298.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_284.{ec_u} D F ec_h0 M

@[reducible, expose] noncomputable def ec72554_752_1_300.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_277.{ec_u} D F ec_h0 M

@[reducible, expose] noncomputable def ec72554_752_1_302.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → ((d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ ec72554_752_1_276.{ec_u} D F ec_h0 M

@[reducible, expose] noncomputable def ec72554_752_1_303.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_285.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_304.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_306.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_282.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_307.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → WithBot.{0} Nat :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_280.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_308.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_288.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_309.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_289.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_310.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_287.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_311.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_306.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_312.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_303.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_313.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_304.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_314.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ ec72554_752_1_309.{ec_u} D F ec_h0 M inst inst_1 a

@[reducible, expose] noncomputable def ec72554_752_1_315.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ ec72554_752_1_312.{ec_u} D F ec_h0 M inst inst_1 a

@[reducible, expose] noncomputable def ec72554_752_1_316.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_313.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_317.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_311.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_318.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ ec72554_752_1_312.{ec_u} D F ec_h0 M inst inst_1

@[reducible, expose] noncomputable def ec72554_752_1_319.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ ec72554_752_1_315.{ec_u} D F ec_h0 M inst inst_1 a

@[reducible, expose] noncomputable def ec72554_752_1_320.{ec_u} :
    (D : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) → (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_278.{ec_u} D F ec_h0 M inst inst_1) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ ec72554_752_1_314.{ec_u} D F ec_h0 M inst inst_1 a

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_ArithmeticTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of the arithmetic laws

`basic` and `fieldLaws` establish the arithmetic structures on an event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A : Fam C)

variable (C)

@[reducible, expose] noncomputable def ec18004_3657_1_108.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) fun (c : C) ↦ Int.instCommRing) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (fun (c : C) ↦ Int.instCommSemiring) fun (c : C) ↦ Int.instLinearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) fun (c : C) ↦ Rat.instField) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.commSemiring) fun (c : C) ↦ Rat.linearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instField) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (fun (c : C) ↦ Real.instCommSemiring) fun (c : C) ↦ Real.linearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_95.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_100.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_102.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_101.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_92.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_93.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_94.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_98.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_99.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M)))))))))))))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (fun (c : C) ↦ Nat.instCommSemiring) fun (c : C) ↦ Nat.instLinearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) fun (c : C) ↦ Int.instCommRing) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (fun (c : C) ↦ Int.instCommSemiring) fun (c : C) ↦ Int.instLinearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) fun (c : C) ↦ Rat.instField) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.commSemiring) fun (c : C) ↦ Rat.linearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instField) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (fun (c : C) ↦ Real.instCommSemiring) fun (c : C) ↦ Real.linearOrder) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_95.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_100.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_102.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_101.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_92.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_93.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_94.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_98.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_3657_1_99.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M)))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.orderLaws.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (fun (c : C) ↦ Nat.instCommSemiring) (fun (c : C) ↦ Nat.instLinearOrder) fun (c : C) ↦ Nat.instIsStrictOrderedRing) (ec18004_3657_1_107.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_StandardNumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operations on number fields for transfer

Packaging costs as `Finsupp`s lets us calculate with them (`+`, `⊔`, etc.) after
transfer without manually threading finite support (or internality) arguments.

Uses the places and normalizations of `Transcendence.Arith`, including for weighted sums.
Also uses the step and tame ramification charge of `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld

open OAI.NumberTheory.Transcendence.Arith
open Filter
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def hit (x : K) : Cost K :=
  onSupport (logAbs x) OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step

end OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGASh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

namespace CDGASh

variable {S : Site} {T : Site} {U : Site} {V : Site}

/-! ## Maps and arrows -/

variable {f f' : Geom T S} {g : Geom U T}
variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U} {D : CDGASh V}
variable {A' : CDGASh S} {B' : CDGASh T}

namespace Map

variable (u : Map f A B)

def piece (i : ℤ) : ModSh.Map u.deg0 (A.piece i) (B.piece i) where
  stalk p := {
    __ := (u.app p).component i
    map_smul' := (u.app p).component_smul i
  }
  good := u.map_piece i

end Map

/-! ## Pullback and constant sheaf -/

end CDGASh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGASh_Coalgebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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
variable (A : S.pt → GA)

variable {p : S.pt}

variable {A}

def overGA {T : Site} {B : T.pt → GA} (f : Geom T S)
    (u : ∀ q, (A (f q)).Hom (B q)) (p : T.pt) :
    (ga A (f p)).Hom (ga B p) where
  f := f.gOverRingHom (fun q => (u q).f)
  map_mem h := Pred.map (f.gMap_pred h) (fun q _ => (u q).map_mem)
  map_sign x := by
    rw [ga_sign, ga_sign]
    dsimp only [ga]
    simp [Geom.gOverRingHom_apply, Geom.map_gOver, Geom.gOver_map]

end

section
variable (A : S.pt → CDGA)

variable {A} {B : S.pt → CDGA} {C : S.pt → CDGA} {T : Site} {D : T.pt → CDGA}

def overCDGA (f : Geom T S)
    (u : ∀ q, (A (f q)).Hom (D q)) (p : T.pt) :
    (cdga A (f p)).Hom (cdga D p) where
  toGA := overGA (A := fun q => A q) (B := fun q => D q) f (fun q => (u q).toGA) p
  map_d x := by
    change f.gOver (fun q => (u q).f) (map (fun q => (A q).d) x) =
      map (fun q => (D q).d) (f.gOver (fun q => (u q).f) x)
    simp [Geom.map_gOver, Geom.gOver_map]

end

end Site.G

open Site (G)

namespace CDGASh

variable {S : Site} {T : Site}

section
variable (A : CDGASh S)

lemma map_iff_coact (B : CDGASh T) (f : Geom T S)
    (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q)) :
    (f.pullSheets A.sheets).Map B.sheets (fun q => (u q).f) ↔
    ∀ p, (B.coact p).comp (u p) =
      (G.overCDGA (A := A.stalk) f u p).comp (A.coact (f p)) := by
  rw [Geom.map_pull_iff_coact]
  exact forall_congr' (fun _ => ⟨fun h => CDGA.Hom.ext h, CDGA.Hom.congr_f⟩)

end

section

variable {A : S.pt → CDGA}

lemma ofCoalgebra_coact (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : G.IsCDGACoaction u) (p) : (ofCoalgebra u h).coact p = u p :=
  ofCoactEq_coact ..

end

end CDGASh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_FormsSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

section

lemma map_of : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).of) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_of p x

instance instHasMulCarrierStalkCDGASheets : D.sheets.HasMul := D.cdga.hasMul

lemma map_Dlog : P.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dlog) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_Dlog p x

lemma map_Dx : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dx) := by
  simpa only [Diff.d_of] using D.cdga.map_d.comp D.map_of

/-! ## Universal property -/

lemma map_of_generators {T : CDGASh Y}
    (u : ∀ p, (D.cdga.stalk (f p)).Hom (T.stalk p))
    (of : (f.pullSheets A.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).of x)))
    (log : (f.pullSheets P.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).Dlog x))) :
    (f.pullSheets D.cdga.sheets).Map T.sheets (fun p => (u p).f) := by
  rw [CDGASh.map_iff_coact]
  rw [Geom.map_pull_iff_coact] at of log
  intro p
  apply Diff.hom_ext
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_of.coact, Geom.gOver_map]
    exact of p x
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_Dlog.coact, Geom.gOver_map]
    exact log p x

section Lift

variable {D} {T : CDGASh Y} {u : ∀ p, A (f p) →+* T.stalk p} {τ : ∀ p, P.M (f p) → T.stalk p}
variable (h : ∀ p, (D.stalk (f p)).IsMap (T.stalk p) (u p) (τ p))
variable (hu : (f.pullSheets A.sheets).Map T.sheets (fun p => u p))
variable (ht : (f.pullSheets P.sheets).Map T.sheets τ)

include hu ht in
def lift : CDGASh.Map f D.cdga T where
  app p := (h p).lift
  map := D.map_of_generators _ (by simpa only [Diff.IsMap.lift_of])
    (by simpa only [Diff.IsMap.lift_Dlog])

@[simp] lemma lift_app (p) : (lift h hu ht).app p = (h p).lift := rfl

end Lift

namespace Allows

variable {D}

def map (h : D.Allows E φ) : CDGASh.Map f D.cdga E.cdga where
  app p := (h p).map
  map := D.map_of_generators _
    (by simpa only [Diff.Allows.map_of] using E.map_of.comp a.good)
    (by simpa only [Diff.Allows.map_Dlog] using E.map_Dlog.comp φ.good)

@[simp] lemma map_app (h : D.Allows E φ) (p) : h.map.app p = (h p).map := rfl

end Allows

/-! ## Pieces as modules -/

def base : A.Equiv D.cdga.deg0 where
  stalk p := (D.stalk p).base
  good := D.map_of

@[simp] lemma base_stalk (p) : D.base p = (D.stalk p).base := rfl

@[implicit_reducible]
def piece (i : ℤ) : ModSh A where
  stalk p := (D.stalk p).cdga.Piece i
  sheets := D.cdga.pieceSheets i
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul (D.cdga.map_piece_val _ k)

lemma map_dx₁ : A.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dx₁) :=
  D.map_Dx

lemma map_dlog₁ : P.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dlog₁) :=
  D.map_Dlog

@[implicit_reducible]
def omega : ModSh A where
  stalk p := (D.stalk p).Omega
  sheets := (D.piece 1).sheets.induceOpen (fun p => (D.stalk p).gen)
    (fun p => (D.stalk p).gen.injective)
    ((Sheets.open_true _).congr (fun p x => (iff_true_intro ((D.stalk p).gen.surjective x)).symm))
  good_zero := (D.piece 1).good_zero.congr fun p _ => (map_zero (D.stalk p).gen).symm
  good_add h k := ((D.piece 1).good_add h k).congr fun p _ => (map_add (D.stalk p).gen ..).symm
  good_neg h := ((D.piece 1).good_neg h).congr fun p _ => (map_neg (D.stalk p).gen _).symm
  good_smul h k := ((D.piece 1).good_smul h k).congr fun p _ =>
    (map_smul (D.stalk p).gen ..).symm

def gen : D.omega.Equiv (D.piece 1) where
  stalk p := (D.stalk p).gen
  good := fun _ _ h => h

@[simp] lemma gen_stalk (p) : D.gen p = (D.stalk p).gen := rfl

lemma map_dx : A.sheets.Map D.omega.sheets (fun p => (D.stalk p).dx) :=
  D.map_dx₁

lemma map_dlog : P.sheets.Map D.omega.sheets (fun p => (D.stalk p).dlog) :=
  D.map_dlog₁

lemma map_ι : D.omega.sheets.Map D.cdga.sheets (fun p => (D.stalk p).ι) :=
  fun _ _ h => h

namespace Allows

variable {D}

def pieceMap (h : D.Allows E φ) (i : ℤ) : ModSh.Map a (D.piece i) (E.piece i) where
  stalk p := (h p).pieceMap i
  good := (h.map.piece i).good

@[simp] lemma pieceMap_stalk (h : D.Allows E φ) (i : ℤ) (p) :
    h.pieceMap i p = (h p).pieceMap i := rfl

def omegaMap (h : D.Allows E φ) : ModSh.Map a D.omega E.omega where
  stalk p := (h p).omegaMap
  good := fun _ _ hs =>
    (h.map.map (f.pull_map D.map_ι hs)).congr (fun p _ => (h p).map_ι _)

@[simp] lemma omegaMap_stalk (h : D.Allows E φ) (p) :
    h.omegaMap p = (h p).omegaMap := rfl

end Allows

end

end OAI.NumberTheory.Transcendence.DiffSh
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Coact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

variable {R : X.pt → Type*} [∀ p, CommSemiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {B : X.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (R p) (B p)]
  {C : X.pt → Type*} [∀ p, AddCommMonoid (C p)] [∀ p, Module (R p) (C p)]
  {p : X.pt} (u : ∀ p, A p →ₗ[R p] B p →ₗ[R p] C p)

def mapBilinear : G A p →ₗ[G R p] G B p →ₗ[G R p] G C p := by
  refine LinearMap.mk₂ _ (map₂ (fun p x y ↦ u p x y)) ?_ ?_ ?_ ?_ <;>
    intro a b c <;>
    induction a, b, c using inductionOn₃ <;>
    simp [← germ_smul, ← germ_add]

lemma mapBilinear_apply (a : G A p) (b : G B p) :
    mapBilinear u a b = map₂ (fun p x y ↦ u p x y) a b := rfl

end Site.G

variable {R : RingSh X}

namespace ModSh

section Constructor

variable {A : X.pt → Type*} [∀ p, AddCommGroup (A p)] [∀ p, Module (R p) (A p)]
  (δ : ∀ p, A p →ₛₗ[R.coact p] G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

lemma coherentAt_of_map₂ {B : X.pt → Type*} {C : X.pt → Type*}
    (b : Sheets B) (c : Sheets C) (g : ∀ p, B p → C p → A p)
    (hg : ∀ p x y, δ p (g p x y) = G.map₂ g (b.coact p x) (c.coact p y))
    (p : X.pt) (x : B p) (y : C p) : CoherentAt δ (g p x y) :=
  ⟨by simp [hg], by
    rw [hg, G.mapLinear_apply, G.dup_map₂, b.dup_coact, c.dup_coact, G.map_map₂,
      G.map₂_map_left, G.map₂_map_right]
    simp_rw [hg]⟩

end Constructor

variable {S : RingSh X}
  {A : X.pt → Type*} {B : X.pt → Type*} {a : Sheets A} {b : Sheets B}

section

variable (M : ModSh R) (N : ModSh S) (σ : R.Hom S)
  (u : ∀ p, M p →ₛₗ[σ p] N p)

lemma mem_mapDomain₂ {g : ∀ p, A p → B p → M p}
    (hg : a.Map₂ b M.sheets g)
    (hug : a.Map₂ b N.sheets (fun p x y ↦ u p (g p x y)))
    (p : X.pt) (x : A p) (y : B p) :
    g p x y ∈ M.mapDomain N σ u p := by
  change N.sheets.coact p _ = G.map (fun p ↦ u p) (M.sheets.coact p _)
  rw [hug.coact, hg.coact, G.map_map₂]

lemma map_of_span₂ {g : ∀ p, A p → B p → M p}
    (hg : a.Map₂ b M.sheets g)
    (hs : ∀ p, Submodule.span (R p) {z | ∃ x y, g p x y = z} = ⊤)
    (hug : a.Map₂ b N.sheets (fun p x y ↦ u p (g p x y))) :
    M.sheets.Map N.sheets (fun p ↦ u p) := by
  refine (map_iff_mem_mapDomain ..).mpr (fun p x ↦ ?_)
  suffices ⊤ ≤ M.mapDomain N σ u p from this trivial
  rw [← hs, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact M.mem_mapDomain₂ N σ u hg hug p x y

end

end ModSh

/-! ### Ring version of the constructor -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Tensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor product of sheaf modules

We give `M.tensor N` with stalks the tensor products, and universal
pairing `M.tmul N`. To construct the sheaf we give a coaction,
using that `Site.G` carries pointwise bilinear maps to bilinear maps.

Like many sheaf constructions, the stalk type is reducible. In particular,
the usual tensor product notation `x ⊗ₜ[R p] y` is available. For `simp`,
beware that discrimination-tree indexing doesn't always identify
`M.tensor N p` with `M p ⊗[R p] N p`. `rw` or `simp -index only` may help.
For new definitions, e.g. maps between tensors, for best results try to
add simp lemmas computing the stalk attribute itself (e.g. the linear map)
rather than the application.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open Site
open scoped TensorProduct

variable {X : Site} {R : RingSh X}

namespace Tensor

variable (M : ModSh R) (N : ModSh R)

def delta (p : X.pt) :
    M p ⊗[R p] N p →ₛₗ[R.coact p] G (fun q ↦ M q ⊗[R q] N q) p :=
  (TensorProduct.lift (G.mapBilinear (fun q ↦ TensorProduct.mk (R q) (M q) (N q)))).comp
    (TensorProduct.map (M.coact p) (N.coact p))

lemma delta_tmul (p : X.pt) (x : M p) (y : N p) :
    delta M N p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  rw [delta, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  exact G.mapBilinear_apply ..

lemma coaction : G.IsCoaction (fun p ↦ delta M N p) := by
  refine ModSh.isCoaction_of_span _ _
    (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p)) ?_
  rintro p _ ⟨x, y, rfl⟩
  exact coherentAt_of_map₂ _ M.sheets N.sheets (fun q a b ↦ a ⊗ₜ[R q] b)
    (delta_tmul M N) p x y

end Tensor

section

variable (M : ModSh R) (N : ModSh R)

abbrev tensor : ModSh R :=
  ofCoact _ (Tensor.coaction M N)

lemma coact_tmul (p : X.pt) (x : M p) (y : N p) :
    (M.tensor N).coact p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  unfold tensor; rw [coact_ofCoact]
  exact Tensor.delta_tmul M N p x y

lemma map₂_tmul :
    M.sheets.Map₂ N.sheets (M.tensor N).sheets (fun p x y ↦ x ⊗ₜ[R p] y) :=
  (Sheets.map₂_iff_coact ..).mpr (coact_tmul M N)

def tmul : M.Pairing N (M.tensor N) where
  stalk p := TensorProduct.mk (R p) (M p) (N p)
  good := map₂_tmul M N

@[simp] lemma tmul_stalk (p : X.pt) :
    M.tmul N p = TensorProduct.mk (R p) (M p) (N p) := rfl

end

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

/-- Test a morphism from tensor product on generators. -/
lemma tensor_map_iff (f : ∀ p, M p ⊗[R p] N p →ₗ[R p] P p) :
    (M.tensor N).sheets.Map P.sheets (fun p ↦ f p) ↔
      M.sheets.Map₂ N.sheets P.sheets (fun p x y ↦ f p (x ⊗ₜ[R p] y)) := by
  constructor
  · intro h _ _ _ hx hy
    exact h (map₂_tmul M N hx hy)
  · exact (M.tensor N).map_of_span₂ P (RingSh.Hom.id R) f (map₂_tmul M N)
      (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p))

def Pairing.lift (b : M.Pairing N P) : (M.tensor N).Hom P where
  stalk p := TensorProduct.lift (b p)
  good := (tensor_map_iff _).mpr (by simp only [TensorProduct.lift.tmul]; exact b.good)

@[simp] lemma Pairing.lift_stalk (b : M.Pairing N P) (p : X.pt) :
    b.lift p = TensorProduct.lift (b p) := rfl

lemma Pairing.lift_tmul (b : M.Pairing N P)
    (p : X.pt) (x : M p) (y : N p) :
    b.lift p (x ⊗ₜ[R p] y) = b p x y :=
  TensorProduct.lift.tmul x y

def Hom.curry (f : (M.tensor N).Hom P) : M.Pairing N P where
  stalk p := TensorProduct.curry (f p)
  good := (tensor_map_iff _).mp f.good

@[simp] lemma Hom.curry_apply (f : (M.tensor N).Hom P) (p : X.pt) (x : M p) (y : N p) :
    f.curry p x y = f p (x ⊗ₜ[R p] y) := rfl

lemma Hom.tensor_ext {f g : (M.tensor N).Hom P}
    (h : ∀ p (x : M p) (y : N p), f p (x ⊗ₜ[R p] y) = g p (x ⊗ₜ[R p] y)) :
    f = g :=
  Hom.ext (funext fun p ↦ TensorProduct.ext' (h p))

@[simp] lemma Hom.lift_curry (f : (M.tensor N).Hom P) : f.curry.lift = f :=
  Hom.tensor_ext (by intro p x y; rw [Pairing.lift_tmul]; rfl)

@[simp] lemma Pairing.curry_lift (b : M.Pairing N P) : b.lift.curry = b := by
  ext
  simp

variable {M' : ModSh R} {N' : ModSh R}

def Hom.tensor (f : M.Hom M') (g : N.Hom N') :
    (M.tensor N).Hom (M'.tensor N') where
  stalk p := TensorProduct.map (f p) (g p)
  good := (tensor_map_iff _).mpr (by
    simp only [TensorProduct.map_tmul]
    exact fun _ _ _ hx hy ↦ map₂_tmul M' N' (f.good hx) (g.good hy))

@[simp] lemma Hom.tensor_stalk (f : M.Hom M') (g : N.Hom N') (p : X.pt) :
    f.tensor g p = TensorProduct.map (f p) (g p) := rfl

def Equiv.tensor (f : M.Equiv M') (g : N.Equiv N') :
    (M.tensor N).Equiv (M'.tensor N') where
  stalk p := TensorProduct.congr (f p) (g p)
  good := (f.toHom.tensor g.toHom).good

@[simp] lemma Equiv.tensor_stalk (f : M.Equiv M') (g : N.Equiv N') (p : X.pt) :
    f.tensor g p = TensorProduct.congr (f p) (g p) := rfl

section Equivalences

variable (M N P)

def tensorLid : (R.self.tensor M).Equiv M where
  stalk p := TensorProduct.lid (R p) (M p)
  good := (tensor_map_iff (M := R.self) (fun p ↦ (TensorProduct.lid (R p) (M p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (M.good_smul hx hy).congr fun _ _ ↦
      (TensorProduct.lid_tmul ..).symm)

def tensorRid : (M.tensor R.self).Equiv M where
  stalk p := TensorProduct.rid (R p) (M p)
  good := (tensor_map_iff (N := R.self) (fun p ↦ (TensorProduct.rid (R p) (M p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (M.good_smul hy hx).congr fun _ _ ↦
      (TensorProduct.rid_tmul ..).symm)

def tensorComm : (M.tensor N).Equiv (N.tensor M) where
  stalk p := TensorProduct.comm (R p) (M p) (N p)
  good := (tensor_map_iff (fun p ↦ (TensorProduct.comm (R p) (M p) (N p)).toLinearMap)).mpr
    (fun _ _ _ hx hy ↦ (map₂_tmul N M hy hx).congr fun _ _ ↦
      (TensorProduct.comm_tmul ..).symm)

def tensorAssoc : ((M.tensor N).tensor P).Equiv (M.tensor (N.tensor P)) where
  stalk p := TensorProduct.assoc (R p) (M p) (N p) (P p)
  good := by
    apply ((M.tensor N).tensor P).map_of_span₂ (M.tensor (N.tensor P)) (RingSh.Hom.id R)
      (fun p ↦ (TensorProduct.assoc (R p) (M p) (N p) (P p)).toLinearMap)
      (a := M.sheets.prod N.sheets) (b := P.sheets)
      (g := fun p xy z ↦ (xy.1 ⊗ₜ[R p] xy.2) ⊗ₜ[R p] z)
      (fun _ _ _ hxy hz ↦ map₂_tmul _ _ (map₂_tmul M N hxy.1 hxy.2) hz)
    · intro p
      refine top_unique ?_
      rintro t -
      change _ ⊗[_] _ at t
      induction t with
      | zero => exact Submodule.zero_mem _
      | add _ _ a b => exact Submodule.add_mem _ a b
      | tmul w z =>
        change M p ⊗[R p] N p at w
        induction w with
        | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
        | add _ _ a b => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ a b
        | tmul x y => exact Submodule.subset_span ⟨(x, y), z, rfl⟩
    · intro _ _ _ hxy hz
      exact (map₂_tmul M _ hxy.1 (map₂_tmul N P hxy.2 hz)).congr
        (fun _ _ ↦ (TensorProduct.assoc_tmul ..).symm)

@[simp] lemma tensorLid_stalk (p : X.pt) : M.tensorLid p = TensorProduct.lid _ _ := rfl
@[simp] lemma tensorRid_stalk (p : X.pt) : M.tensorRid p = TensorProduct.rid _ _ := rfl
@[simp] lemma tensorComm_stalk (p : X.pt) : M.tensorComm N p = TensorProduct.comm _ _ _ := rfl
@[simp] lemma tensorAssoc_stalk (p : X.pt) :
    M.tensorAssoc N P p = TensorProduct.assoc _ _ _ _ := rfl

end Equivalences

/-! ## Semilinear maps on tensors -/

namespace Map

variable {Y : Site} {S : RingSh Y} {f : Geom X Y}
  {φ : RingSh.Map f S R}
  {A : ModSh S} {B : ModSh S}

lemma tensor_map_iff (g : ∀ p, A (f p) ⊗[S (f p)] B (f p) →ₛₗ[φ p] M p) :
    (f.pullSheets (A.tensor B).sheets).Map M.sheets (fun p ↦ g p) ↔
      (f.pullSheets A.sheets).Map₂ (f.pullSheets B.sheets) M.sheets
        (fun p x y ↦ g p (x ⊗ₜ[S (f p)] y)) := by
  constructor
  · intro h _ _ _ hx hy
    exact h (f.pull_map₂ (map₂_tmul A B) hx hy)
  · exact (f.pullMod (A.tensor B)).map_of_span₂ M φ.toHom g (f.pull_map₂ (map₂_tmul A B))
      (fun p ↦ TensorProduct.span_tmul_eq_top (S (f p)) (A (f p)) (B (f p)))

def tensor (u : Map φ A M) (v : Map φ B N) : Map φ (A.tensor B) (M.tensor N) where
  stalk p := TensorProduct.map (u p) (v p)
  good := (tensor_map_iff _).mpr (fun _ _ _ hx hy ↦
    (map₂_tmul M N (u.good hx) (v.good hy)).congr fun _ _ ↦ (TensorProduct.map_tmul ..).symm)

@[simp] lemma tensor_stalk (u : Map φ A M) (v : Map φ B N) (p : X.pt) :
    u.tensor v p = TensorProduct.map (u p) (v p) := rfl

end Map

namespace Pairing

variable (b : M.Pairing N P) {P' : ModSh R}

def flip : N.Pairing M P where
  stalk p := (b p).flip
  good _ _ _ hx hy := b.good hy hx

def precomp (f : M'.Hom M) (g : N'.Hom N) : M'.Pairing N' P where
  stalk p := (b p).compl₁₂ (f p) (g p)
  good _ _ _ hx hy := b.good (f.good hx) (g.good hy)

def postcomp (f : P.Hom P') : M.Pairing N P' where
  stalk p := (b p).compr₂ (f p)
  good _ _ _ hx hy := f.good (b.good hx hy)

@[simp] lemma flip_stalk (p : X.pt) : b.flip p = (b p).flip := rfl

@[simp] lemma precomp_stalk (f : M'.Hom M) (g : N'.Hom N) (p : X.pt) :
    b.precomp f g p = (b p).compl₁₂ (f p) (g p) := rfl

@[simp] lemma postcomp_stalk (f : P.Hom P') (p : X.pt) :
    b.postcomp f p = (b p).compr₂ (f p) := rfl

def smul (M : ModSh R) : R.self.Pairing M M where
  stalk p := LinearMap.lsmul (R p) (M p)
  good _ _ _ := M.good_smul

@[simp] lemma smul_stalk (p : X.pt) : smul M p = LinearMap.lsmul (R p) (M p) := rfl

def applySections (x : M.Sections) : N.Hom P where
  stalk p := b p (x p ())
  good _ _ hy := b.good (x.isGlobal _) hy

@[simp] lemma applySections_stalk (x : M.Sections) (p : X.pt) :
    b.applySections x p = b p (x p ()) := rfl

variable {D : X.pt → Type*}

def «over» (d : Sheets D) :
    M.Over d →ₗ[R.Over d] N.Over d →ₗ[R.Over d] P.Over d := by
  refine LinearMap.mk₂ _ (fun s t ↦
    ⟨fun p x ↦ b p (s p x) (t p x), fun _ _ h ↦ b.good (s.map h) (t.map h)⟩)
    ?_ ?_ ?_ ?_
  · intro _ _ _; ext p x; exact map_add ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_smul ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_add (b p _) _ _
  · intro _ _ _; ext p x; exact map_smul (b p _) _ _

def sections : M.Sections →ₗ[R.Sections] N.Sections →ₗ[R.Sections] P.Sections :=
  b.over _

def sec (U : X.Obj) :
    M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U :=
  b.over _

@[simp] lemma over_apply {d : Sheets D} (s : M.Over d) (t : N.Over d) (p : X.pt) (x : D p) :
    b.over d s t p x = b p (s p x) (t p x) := rfl

@[simp] lemma sections_apply (s : M.Sections) (t : N.Sections) (p : X.pt) (x : Unit) :
    b.sections s t p x = b p (s p x) (t p x) := rfl

@[simp] lemma sec_apply {U : X.Obj} (s : M.Sec U) (t : N.Sec U) (p : X.pt) (x : X.ptOver U p) :
    b.sec U s t p x = b p (s p x) (t p x) := rfl

def rawMap : M.Raw →ₗ[R.Raw] N.Raw →ₗ[R.Raw] P.Raw :=
  LinearMap.mk₂ _ (fun s t p ↦ b p (s p) (t p))
    (fun _ _ _ ↦ funext fun p ↦ map_add ((b p).flip _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_smul ((b p).flip _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_add (b p _) _ _)
    (fun _ _ _ ↦ funext fun p ↦ map_smul (b p _) _ _)

@[simp] lemma rawMap_apply (s : M.Raw) (t : N.Raw) (p : X.pt) :
    b.rawMap s t p = b p (s p) (t p) := rfl

end Pairing

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Generates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generators of a sheaf module

A family in a sheaf module indexed by an auxiliary sheaf generates
the module if its stalkwise span is the top submodule. We package this
property (and well-definedness) as `ModSh.Generates`, and show how it
allows testing the sheaf map condition for linear and bilinear maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open scoped TensorProduct

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

structure Generates (M : ModSh R) (a : Sheets A) (g : ∀ p, A p → M p) : Prop where
  good : a.Map M.sheets g
  span (p : X.pt) : Submodule.span (R p) (Set.range (g p)) = ⊤

namespace Generates

lemma map_sl_iff {S : RingSh X} (hg : Generates M a g)
    (N : ModSh S) (σ : R.Hom S) (u : ∀ p, M p →ₛₗ[σ p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  ⟨fun h ↦ h.comp hg.good, M.map_of_span N σ u hg.good hg.span⟩

lemma map_iff (hg : Generates M a g) (N : ModSh R) (u : ∀ p, M p →ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  hg.map_sl_iff N (RingSh.Hom.id R) u

end Generates

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_DiffSh_Universal
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal property of differential sheaf

For any of our differential calculi, the 1-forms represent sheaf derivations
satisfying the stated relations (including log, base-relative, chain rules as
appropriate). In the ordinary case (or more generally strict relative) the
log part can be left out.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

variable (N : ModSh A)

@[ext] structure Derivation where
  dx : A.sheets.Hom N.sheets
  dlog : P.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsDeriv (RingHom.id _) (dx p) (dlog p)

@[ext] structure OrdinaryDerivation where
  dx : A.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsOrd (RingHom.id _) (dx p)

def derivation : D.Derivation D.omega where
  dx := ⟨_, D.map_dx⟩
  dlog := ⟨_, D.map_dlog⟩
  spec p := (D.stalk p).isDeriv

variable {D N}

def Derivation.postcomp {M : ModSh A} (δ : D.Derivation N) (f : N.Hom M) :
    D.Derivation M where
  dx := Sheets.Hom.comp ⟨_, f.good⟩ δ.dx
  dlog := Sheets.Hom.comp ⟨_, f.good⟩ δ.dlog
  spec p := (δ.spec p).map (f p)

def Derivation.ordinary (δ : D.Derivation N) : D.OrdinaryDerivation N :=
  ⟨δ.dx, fun p => (δ.spec p).isOrd⟩

variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B}
  {f : Geom X Y} {a : RingSh.Map f B A} {φ : Q.Map P a}

lemma generates_dx (h : φ.IsStrict) :
    (rel φ).omega.Generates A.sheets (fun p => ((rel φ).stalk p).dx) where
  good := (rel φ).map_dx
  span p := by
    refine top_unique (fun w hw => ?_)
    clear hw
    obtain ⟨w,rfl⟩ := (Diff.rel_ordinary_bijective (h p)).surjective w
    induction w using Diff.triv_induction with
    | dx a =>
      exact Submodule.subset_span ⟨a, (((rel φ).stalk p).ordinary_allows.omegaMap_dx a).symm⟩
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem ordinary_universal (h : φ.IsStrict) (N : ModSh A) :
    Function.Bijective (fun f : (rel φ).omega.Hom N =>
      ((rel φ).derivation.postcomp f).ordinary) := by
  constructor
  · intro f g e
    refine ModSh.Hom.ext (funext fun p => LinearMap.ext_on ((generates_dx h).span p) ?_)
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun δ => δ.dx p x) e
  · intro δ
    choose τ d using fun p => Diff.IsOrd.rel_lift (δ.spec p) (h p)
    refine ⟨⟨fun p => (d p).lift, ?_⟩, ?_⟩
    · exact ((generates_dx h).map_iff N _).mpr fun _ _ k =>
        (δ.dx.map k).congr fun p _ => ((d p).lift_dx _).symm
    · ext p a; exact (d p).lift_dx a

end OAI.NumberTheory.Transcendence.DiffSh
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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
@[simp] lemma verAux_apply (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.verAux h x p = sign p • (X p).d (by 
                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@id (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j p)) (@Decidable.byContradiction (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) (Int.instDecidableEq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) fun (a : Not (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) False (@Int.lt_or_gt_of_ne (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool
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
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int
    (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int
    (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))
    (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j
    (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))))))))) (x p) := rfl

/-- Product total, differential `d_h + sign p • d_v`. -/
@[implicit_reducible] def tot (T : Tower X) : Cx where
  E i := .of (T.Entries i)
  d h := T.horAux h + T.verAux h
  d_d {i j k} h g x := by
    change (T.horAux g + T.verAux g) ((T.horAux h + T.verAux h) x) = 0
    funext p
    match p with
    | 0 => simp
    | 1 => simp [← Cx.Hom.comm]
    | p+1+1 => simp [← Cx.Hom.comm]

def eval (p : ℕ) : T.tot.E i →+ (X p).E (vdeg i p) := Pi.evalAddMonoidHom _ p
def pack (T : Tower X) (x : T.Entries i) : T.tot.E i := x

@[simp] lemma eval_pack (x : T.Entries i) (p : ℕ) : eval p (T.pack x) = x p := rfl
@[simp] lemma pack_eval (x : T.tot.E i) : T.pack (fun p => eval p x) = x := rfl

@[ext] lemma tot_ext {x y : T.tot.E i} (h : ∀ p, eval p x = eval p y) : x = y :=
  funext h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma eval_reindex (p : ℕ) (h : i=j) (x : T.tot.E i) :
    eval p (T.tot.reindex h x) = (X p).reindex (by 
                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j p)) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq i j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq i j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j
    (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval
    (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))))))))) (eval p x) := by subst j; rfl

/-- Horizontal part. -/
def hor (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.horAux h
/-- Vertical part (signed). -/
def ver (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.verAux h

@[simp] lemma eval_zero_hor (h : i+1=j) (x : T.tot.E i) : eval 0 (T.hor h x) = 0 := rfl

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Pole
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pole test for vector bundles

A section of a vector bundle on an integral scheme is determined by its
germ at the generic point. In the locally Noetherian normal case,
the only obstructions to extending are at discrete valuation rings
among the stalks. Also apply to differential forms.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y z : X}

variable [IsIntegral X]

instance instIsDomainOs (x : X) : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

/-- The generic stalk is a field. Use as a local instance. -/
@[implicit_reducible]
def fieldGeneric : Field (X.Os (genericPoint X)) :=
  inferInstanceAs (Field X.functionField)

end AlgebraicGeometry.Scheme

/-! ## Simple poles of logarithmic forms

At a DVR, regular forms give a sign-stable subring `S` of rational
forms containing functions and their differentials on the valuation
ring. It suffices to know these inclusions. We construct a larger
subring containing all dlogs, multiplying which by any small function
lands in `S`.
-/
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

instance instIsLocalHomOsCarrierResidueFieldRingHomRes (x : X) : IsLocalHom (X.res x) :=
  .of_surjective _ (res_surjective x)

namespace pt

lemma range_eval (a : X.pt K) : Set.range a.eval = Set.range a.evalRes := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, (eval_eq_evalRes ..).symm⟩
  rintro _ ⟨r, rfl⟩
  obtain ⟨z, rfl⟩ := res_surjective _ r
  obtain ⟨s, _, rfl⟩ := X.exists_regAt z
  exact ⟨s, eval_eq_evalRes ..⟩

lemma range_evalRes' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalRes' x h) = Set.range a.eval := by
  subst x
  exact (range_eval a).symm

/-- Field extension is injective on points. -/
lemma map_field_injective (j : K →+* L) :
    Function.Injective (fun a : X.pt K ↦ a.map j) := by
  intro a b h
  change a.map j = b.map j at h
  refine eq_of_eval a b ?_ (fun s ↦ j.injective ?_)
  · rw [← support_map a j, ← support_map b j, h]
  · rw [← eval_map, ← eval_map, h]

/-- Field of definition criterion, no finiteness hypotheses. -/
lemma exists_map_field_iff (j : K →+* L) (a : X.pt L) :
    (∃ b : X.pt K, b.map j = a) ↔ Set.range a.eval ⊆ Set.range j := by
  constructor
  · rintro ⟨b, rfl⟩ _ ⟨s, rfl⟩
    exact ⟨_, (eval_map ..).symm⟩
  rw [range_eval]
  intro h
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ he ↦ j.injective (congrArg Subtype.val he), j.rangeRestrict_surjective⟩
  let g := a.evalRes.codRestrict j.range fun r ↦ h ⟨r, rfl⟩
  let f := e.symm.toRingHom.comp g
  have hf : j.comp f = a.evalRes := RingHom.ext fun r ↦
    congrArg Subtype.val (e.apply_symm_apply (g r))
  exact ⟨(X.ptRes _).map f, by rw [map_map, hf, ptRes_map_evalRes]⟩

end pt

namespace pt

variable {S : Scheme.{u}} {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S}

lemma coe_evalField (a : X.pt K) : (a.evalField : Set K) = Set.range a.eval :=
  (range_eval _).symm

lemma evalField_pt_le (f : X ⟶ Y) (a : X.pt K) :
    (f.pt a).evalField ≤ a.evalField := by
  rw [← SetLike.coe_subset_coe, coe_evalField, coe_evalField]
  exact range_eval_pt_subset ..

end pt
end Scheme

open Scheme.pt

namespace Scheme.pt

lemma range_evalOs' (a : X.pt K) (x : X) (h : a.support = x) :
    Set.range (a.evalOs' x h) = Set.range a.eval := by
  rw [← evalRes'_comp_res, RingHom.coe_comp, Set.range_comp, (res_surjective _).range_eq,
    Set.image_univ, range_evalRes']

lemma range_evalOs (a : X.pt K) : Set.range a.evalOs = Set.range a.eval :=
  range_evalOs' a _ rfl

lemma mem_evalField_frac (a : X.pt K) (p : R →+* X.Os a.support) (M : Submonoid R)
    (hp : letI := p.toAlgebra; IsLocalization M (X.Os a.support))
    (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.evalOs (p s) ≠ 0 ∧ k = a.evalOs (p r) / a.evalOs (p s) := by
  have he : (a.evalField : Set K) = Set.range a.evalOs := by
    rw [coe_evalField, range_evalOs]
  constructor
  · let := p.toAlgebra
    have : IsLocalization M (X.Os a.support) := hp
    intro hk
    obtain ⟨z, rfl⟩ := he.le hk
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj M z
    have hu : a.evalOs (p s) ≠ 0 := ((IsLocalization.map_units _ s).map a.evalOs).ne_zero
    exact ⟨r, s, hu, (eq_div_iff hu).mpr (by rw [← map_mul]; exact congrArg a.evalOs h)⟩
  · rintro ⟨r, s, -, rfl⟩
    exact a.evalField.div_mem (he.ge ⟨_, rfl⟩) (he.ge ⟨_, rfl⟩)

lemma mem_evalField_sp (a : (Sp R).pt K) (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.toRingHom s ≠ 0 ∧ k = a.toRingHom r / a.toRingHom s := by
  simp only [← Sp.eval_raw]
  simp only [eval_def, Sp.raw_apply]
  exact mem_evalField_frac a _ _ (Sp.isLocalization_ptOs _) k

lemma evalField_eq_sp (a : (Sp R).pt K) :
    a.evalField = Subfield.closure (Set.range a.toRingHom) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (by
    rw [coe_evalField]
    rintro _ ⟨r, rfl⟩
    exact ⟨_, Sp.eval_raw ..⟩))
  intro k hk
  obtain ⟨r, s, _, rfl⟩ := (mem_evalField_sp a k).mp hk
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨r, rfl⟩)
    (Subfield.subset_closure ⟨s, rfl⟩)

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty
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

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

end Compare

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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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

instance instAlgebraOsFn (x : X) : Algebra (X.Os x) X.Fn := (X.toFn x).toAlgebra

instance instIsFractionRingOsFn (x : X) : IsFractionRing (X.Os x) X.Fn :=
  inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)

lemma toFn_injective (x : X) : Function.Injective (X.toFn x) :=
  IsFractionRing.injective (X.Os x) X.Fn

instance instIsDominantHomFnPtFn : IsDominant X.ptFn.hom := by
  rw [isDominant_iff]
  intro y
  exact ((genericPoint_spec X).specializes trivial).mem_closed isClosed_closure
    (subset_closure ⟨_, X.support_ptFn⟩)

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_RationalSections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

def fnLocal (x : X) : Subring X.Fn :=
  (X.toFn x).range

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_SectionOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AlgebraicGeometry.Scheme

lemma atGen_unit_ne_zero (X : Scheme.{0}) [IsIntegral X] (u : X.Rawˣ) :
    X.atGen u.val ≠ 0 :=
  (u.isUnit.map _).ne_zero

@[expose] def toFnEquiv (X : Scheme.{0}) [IsIntegral X] (x : X) :
    X.Os x ≃+* X.fnLocal x :=
  RingEquiv.ofBijective (X.toFn x).rangeRestrict
    ⟨fun _ _ h => X.toFn_injective x (congrArg Subtype.val h), (X.toFn x).rangeRestrict_surjective⟩

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.Os x} (ha : IsUnit a) :
    (X.toFn x a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

end AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence.LineBundle
end
end
end


