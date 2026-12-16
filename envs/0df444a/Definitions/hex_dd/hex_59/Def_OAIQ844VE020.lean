-- Prove2me | Definitions.hex_dd.hex_59.Def_OAIQ844VE020
-- name    : OAIQ844VE020
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:49:36.764558+00:00
-- url     : https://prove2.me/theorems/dd596802-3d6a-5b58-92f5-1c12f92b8542
-- title:
--   Definitions bundle OAIQ844VE020 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 376 declarations of OpenAI's Lean: 292 definitions, 2 inductive types or structures, 9 instances and 73 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_0`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_1`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_10`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_100`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_101`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_102`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_103`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_104`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_105`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_106`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_107`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_108`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_109`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_11`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_110`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_111`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_112`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_113`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_114`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_115`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_116`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_117`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_118`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_119`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_12`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_120`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_121`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_122`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_123`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_124`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_125`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_126`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_127`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_128`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_129`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_13`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_130`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_131`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_132`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec18004_2226_1_133` and 254 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_FiniteTuples`, `EffectiveVojta_ManySortedModel_ArithmeticTransfer`, `EffectiveVojta_ManySortedModel_Operations`, `EffectiveVojta_Quotation`, `Transcendence_Deep_CDGA_Basic`, `Transcendence_Deep_CDGA_Eps`, `Transcendence_Deep_CDGA_Exterior`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Deep_ProjectiveLine_Line`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Log_Diff`, `Transcendence_Geo_Log_Kaehler`, `Transcendence_Geo_Log_Ordinary`, `Transcendence_Geo_Log_Prelog`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_Point_AChart`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_LocalYoneda`, `Transcendence_Geo_Point_SFT`, `Transcendence_Geo_Proj_Projective`, `Transcendence_Geo_Scheme_StalkInstances`, `Transcendence_Geo_Smooth_Regular`, `Transcendence_Shared_MvPolynomial_Hasse`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000`, `OAIQ844VE001` and `OAIQ844VE002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE045`, `OAIQ844VE046`, `OAIQ844VE047`, `OAIQ844VE048`, `OAIQ844VE049`, `OAIQ844VE053`, `OAIQ844VE054` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Image
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_08.hex_53.Def_OAIQ844VE001
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

variable (A : Fam C)

theorem raw_succ (n : ℕ) : M.raw (n + 1) = M.succ (M.raw n) := rfl

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FiniteTuples
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External finite tuples of internal elements

`M.list` and `M.pack` produce an internal list and a function on internal
naturals, respectively. Use `list_nil` and `list_cons` for the list equations.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

universe u
variable {C : Type u}

namespace ManySortedModel

variable (M : ManySortedModel C) {A B : Fam C}

theorem list_nil : M.list (A := A) [] = M.lnil := by with_unfolding_all rfl

theorem list_cons (x : M.ty A) (xs : List (M.ty A)) :
    M.list (x :: xs) = M.lcons x (M.list xs) := by with_unfolding_all rfl

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_ArithmeticTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

@[reducible, expose] noncomputable def ec18004_617_1_162.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0) fun (c : C) ↦ @Nat.cast_injective.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) (ec_h1 c)) (ec18004_617_1_161.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_617_1_163.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0) fun (c : C) ↦ @Nat.cast_zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) (ec18004_617_1_162.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_617_1_164.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0) fun (c : C) ↦ @Nat.cast_one.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) (ec18004_617_1_163.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_617_1_165.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0) fun (c : C) ↦ @Nat.cast_add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) (ec18004_617_1_164.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_0.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_1.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_1.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_2226_1_5.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_2.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_6.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_1.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_7.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_0.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2226_1_0.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_8.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_0.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2226_1_0.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_9.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_10.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_0.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2226_1_0.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_11 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec18004_2226_1_12.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_0.{ec_u} C)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_8.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_13 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible, expose] noncomputable def ec18004_2226_1_14.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_3.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_15 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible, expose] noncomputable def ec18004_2226_1_16.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_0.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_10.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_17.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_0.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_0.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_0.{ec_u} C) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2226_1_0.{ec_u} C) A

@[reducible, expose] noncomputable def ec18004_2226_1_18.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_0.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_7.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_19.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_5.{ec_u} C A (ec18004_2226_1_0.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_20.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_1.{ec_u} C A (ec18004_2226_1_4.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_21.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_9.{ec_u} C (ec18004_2226_1_0.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_22.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_1.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_23.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_19.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_24.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_19.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_25.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_26.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_5.{ec_u} C A (ec18004_2226_1_19.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_27.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_9.{ec_u} C (ec18004_2226_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_28.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec18004_2226_1_26.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_29.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_2226_1_26.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_30.{ec_u} :
    (C : Type ec_u) → (A A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A_1 c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2226_1_26.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_31.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2226_1_26.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_32.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_26.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_33.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_34.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_35.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_36.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2226_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_37.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2226_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_38.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_5.{ec_u} C A (ec18004_2226_1_26.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_39.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_34.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_2226_1_40.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_27.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2226_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_41.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_26.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A A

@[reducible, expose] noncomputable def ec18004_2226_1_42.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_34.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_43.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A (ec18004_2226_1_12.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_44.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_37.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_2226_1_45.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2226_1_38.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_46.{ec_u} :
    (C : Type ec_u) → (A A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A_1 c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2226_1_38.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_47.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_2226_1_38.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_48.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec18004_2226_1_37.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_49.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_50.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2226_1_19.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) A A (ec18004_2226_1_12.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_51.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_52.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_2226_1_4.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_4.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_34.{ec_u} C A (ec18004_2226_1_4.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_53.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_2226_1_54.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_6.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_34.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_55.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_53.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_2226_1_56.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2226_1_20.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_20.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_30.{ec_u} C A (ec18004_2226_1_20.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_57.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_53.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2226_1_58.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2226_1_22.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_22.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_30.{ec_u} C A (ec18004_2226_1_22.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_59.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_2226_1_4.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_4.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_53.{ec_u} C A (ec18004_2226_1_4.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_60.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_6.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_2226_1_53.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_61.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2226_1_20.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_20.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_46.{ec_u} C A (ec18004_2226_1_20.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_62.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_33.{ec_u} C A (ec18004_2226_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_63.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2226_1_22.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_22.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_46.{ec_u} C A (ec18004_2226_1_22.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_64.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))

@[reducible, expose] noncomputable def ec18004_2226_1_65.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2226_1_21.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2226_1_66.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_33.{ec_u} C A (ec18004_2226_1_50.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_67.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_51.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A)

@[reducible, expose] noncomputable def ec18004_2226_1_68.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2226_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_2226_1_21.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec18004_2226_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2226_1_69.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_51.{ec_u} C A (ec18004_2226_1_41.{ec_u} C A (ec18004_2226_1_23.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_70.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_2226_1_51.{ec_u} C A (ec18004_2226_1_41.{ec_u} C A (ec18004_2226_1_50.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_71.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_27.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @ec18004_2226_1_48.{ec_u} C A (ec18004_2226_1_36.{ec_u} C (ec18004_2226_1_3.{ec_u} C A) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toNatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) n)

@[reducible, expose] noncomputable def ec18004_2226_1_72.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_6.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_54.{ec_u} C A (ec18004_2226_1_58.{ec_u} C A ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b)

@[reducible, expose] noncomputable def ec18004_2226_1_73.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_4.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_59.{ec_u} C A (ec18004_2226_1_61.{ec_u} C A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) a b)

@[reducible, expose] noncomputable def ec18004_2226_1_74.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_4.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_59.{ec_u} C A (ec18004_2226_1_61.{ec_u} C A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) a b)

@[reducible, expose] noncomputable def ec18004_2226_1_75.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_6.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_60.{ec_u} C A (ec18004_2226_1_63.{ec_u} C A ec18004_2226_1_15 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLT.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b)

@[reducible, expose] noncomputable def ec18004_2226_1_76.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (ec18004_2226_1_6.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_60.{ec_u} C A (ec18004_2226_1_63.{ec_u} C A ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b)

@[reducible, expose] noncomputable def ec18004_2226_1_77.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) (@ec18004_2226_1_25.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec18004_2226_1_25.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2226_1_19.{ec_u} C A) (ec18004_2226_1_22.{ec_u} C A) ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b) (ec18004_2226_1_43.{ec_u} C A)) (ec18004_2226_1_43.{ec_u} C A)))

@[reducible, expose] noncomputable def ec18004_2226_1_78.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_35.{ec_u} C A (ec18004_2226_1_39.{ec_u} C A (ec18004_2226_1_52.{ec_u} C A (ec18004_2226_1_56.{ec_u} C A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000786001433) (instOfNatNat (nat_lit 1000118000786001433)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @Min.min.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toMin.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))) a b) (ec18004_2226_1_66.{ec_u} C A)) (ec18004_2226_1_62.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_79.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_35.{ec_u} C A (ec18004_2226_1_39.{ec_u} C A (ec18004_2226_1_52.{ec_u} C A (ec18004_2226_1_56.{ec_u} C A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000778001419) (instOfNatNat (nat_lit 1000118000778001419)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeSup.toMax.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeSup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))) a b) (ec18004_2226_1_66.{ec_u} C A)) (ec18004_2226_1_62.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_80.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_55.{ec_u} C A (ec18004_2226_1_74.{ec_u} C A ec_h0 (ec18004_2226_1_70.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_81.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_55.{ec_u} C A (ec18004_2226_1_73.{ec_u} C A ec_h0 (ec18004_2226_1_70.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_82.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_76.{ec_u} C A ec_h1 (ec18004_2226_1_70.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_83.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_75.{ec_u} C A ec_h1 (ec18004_2226_1_46.{ec_u} C A A ec18004_2226_1_11 (ec18004_2226_1_64.{ec_u} C A ec_h0)))

@[reducible, expose] noncomputable def ec18004_2226_1_84.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_31.{ec_u} C A (ec18004_2226_1_42.{ec_u} C A (ec18004_2226_1_72.{ec_u} C A ec_h1 (ec18004_2226_1_62.{ec_u} C A)) (ec18004_2226_1_66.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_85.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_31.{ec_u} C A (ec18004_2226_1_42.{ec_u} C A (ec18004_2226_1_72.{ec_u} C A ec_h1 (ec18004_2226_1_66.{ec_u} C A)) (ec18004_2226_1_62.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_86.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2226_1_0.{ec_u} C) (@ec18004_2226_1_17.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec18004_2226_1_17.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A) (ec18004_2226_1_7.{ec_u} C (ec18004_2226_1_22.{ec_u} C A) ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b) (ec18004_2226_1_18.{ec_u} C A ec18004_2226_1_11 (ec18004_2226_1_64.{ec_u} C A ec_h0))) (ec18004_2226_1_18.{ec_u} C A (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))) fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))))))

@[reducible, expose] noncomputable def ec18004_2226_1_87.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_29.{ec_u} C A (ec18004_2226_1_84.{ec_u} C A ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_88.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_29.{ec_u} C A (ec18004_2226_1_85.{ec_u} C A ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_89.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_80.{ec_u} C A ec_h0 (ec18004_2226_1_67.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_90.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_81.{ec_u} C A ec_h0 (ec18004_2226_1_67.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_2226_1_91.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_76.{ec_u} C A ec_h1 (ec18004_2226_1_69.{ec_u} C A)) (ec18004_2226_1_67.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_92.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_29.{ec_u} C A (ec18004_2226_1_88.{ec_u} C A ec_h1 (ec18004_2226_1_28.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_2226_1_93.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_38.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_82.{ec_u} C A ec_h1 (ec18004_2226_1_69.{ec_u} C A)))

@[reducible, expose] noncomputable def ec18004_2226_1_94.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.or.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_85.{ec_u} C A ec_h1) (ec18004_2226_1_84.{ec_u} C A ec_h1)))

@[reducible, expose] noncomputable def ec18004_2226_1_95.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_88.{ec_u} C A ec_h1 (ec18004_2226_1_79.{ec_u} C A ec_h1 (ec18004_2226_1_62.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_2226_1_96.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_88.{ec_u} C A ec_h1 (ec18004_2226_1_78.{ec_u} C A ec_h1 (ec18004_2226_1_66.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_2226_1_97.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_92.{ec_u} C A ec_h1 (ec18004_2226_1_78.{ec_u} C A ec_h1 (ec18004_2226_1_62.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_2226_1_98.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_92.{ec_u} C A ec_h1 (ec18004_2226_1_79.{ec_u} C A ec_h1 (ec18004_2226_1_66.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_2226_1_99.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_88.{ec_u} C A ec_h1 (ec18004_2226_1_87.{ec_u} C A ec_h1 (ec18004_2226_1_35.{ec_u} C A (ec18004_2226_1_66.{ec_u} C A) (ec18004_2226_1_62.{ec_u} C A)))))

@[reducible, expose] noncomputable def ec18004_2226_1_100.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @ec18004_2226_1_10.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2226_1_21.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff.{ec_u} C (ec18004_2226_1_27.{ec_u} C) (ec18004_2226_1_40.{ec_u} C (@ec18004_2226_1_44.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec18004_2226_1_44.{ec_u} C A (ec18004_2226_1_6.{ec_u} C A) (ec18004_2226_1_36.{ec_u} C (ec18004_2226_1_22.{ec_u} C A) ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b) (ec18004_2226_1_71.{ec_u} C A ec_h0 (ec18004_2226_1_68.{ec_u} C))) (ec18004_2226_1_71.{ec_u} C A ec_h0 (ec18004_2226_1_65.{ec_u} C)))) (ec18004_2226_1_40.{ec_u} C (@ec18004_2226_1_48.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec18004_2226_1_48.{ec_u} C (ec18004_2226_1_14.{ec_u} C) (ec18004_2226_1_36.{ec_u} C (ec18004_2226_1_3.{ec_u} C (ec18004_2226_1_14.{ec_u} C)) ec18004_2226_1_13 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLENat a b) (ec18004_2226_1_68.{ec_u} C)) (ec18004_2226_1_65.{ec_u} C)))))

@[reducible, expose] noncomputable def ec18004_2226_1_101.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_31.{ec_u} C A (ec18004_2226_1_42.{ec_u} C A (ec18004_2226_1_54.{ec_u} C A (ec18004_2226_1_58.{ec_u} C A ec18004_2226_1_15 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLT.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) a b) (ec18004_2226_1_66.{ec_u} C A)) (ec18004_2226_1_62.{ec_u} C A))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec18004_2226_1_26.{ec_u} C A) (ec18004_2226_1_85.{ec_u} C A ec_h1) (ec18004_2226_1_87.{ec_u} C A ec_h1 (ec18004_2226_1_28.{ec_u} C A)))))

@[reducible, expose] noncomputable def ec18004_2226_1_102.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_32.{ec_u} C A (ec18004_2226_1_93.{ec_u} C A ec_h1 (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_91.{ec_u} C A ec_h1) (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_82.{ec_u} C A ec_h1 (ec18004_2226_1_67.{ec_u} C A)))))))

@[reducible, expose] noncomputable def ec18004_2226_1_103.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_32.{ec_u} C A (ec18004_2226_1_93.{ec_u} C A ec_h1 (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_76.{ec_u} C A ec_h1 (ec18004_2226_1_89.{ec_u} C A ec_h0)) (ec18004_2226_1_55.{ec_u} C A (ec18004_2226_1_74.{ec_u} C A ec_h0 (ec18004_2226_1_69.{ec_u} C A)) (ec18004_2226_1_67.{ec_u} C A)))))))

@[reducible, expose] noncomputable def ec18004_2226_1_104.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_32.{ec_u} C A (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_76.{ec_u} C A ec_h1 (ec18004_2226_1_80.{ec_u} C A ec_h0 (ec18004_2226_1_69.{ec_u} C A))) (ec18004_2226_1_89.{ec_u} C A ec_h0))) (ec18004_2226_1_91.{ec_u} C A ec_h1))))

@[reducible, expose] noncomputable def ec18004_2226_1_105.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_32.{ec_u} C A (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_75.{ec_u} C A ec_h1 (ec18004_2226_1_70.{ec_u} C A)) (ec18004_2226_1_69.{ec_u} C A))) (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_83.{ec_u} C A ec_h0 ec_h1 (ec18004_2226_1_67.{ec_u} C A))) (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_75.{ec_u} C A ec_h1 (ec18004_2226_1_90.{ec_u} C A ec_h0)) (ec18004_2226_1_55.{ec_u} C A (ec18004_2226_1_73.{ec_u} C A ec_h0 (ec18004_2226_1_69.{ec_u} C A)) (ec18004_2226_1_67.{ec_u} C A))))))))

@[reducible, expose] noncomputable def ec18004_2226_1_106.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2226_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_2226_1_16.{ec_u} C A (ec18004_2226_1_24.{ec_u} C A (ec18004_2226_1_32.{ec_u} C A (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_83.{ec_u} C A ec_h0 ec_h1 (ec18004_2226_1_70.{ec_u} C A))) (ec18004_2226_1_47.{ec_u} C A (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_75.{ec_u} C A ec_h1 (ec18004_2226_1_69.{ec_u} C A)) (ec18004_2226_1_67.{ec_u} C A))) (ec18004_2226_1_45.{ec_u} C A (ec18004_2226_1_57.{ec_u} C A (ec18004_2226_1_75.{ec_u} C A ec_h1 (ec18004_2226_1_81.{ec_u} C A ec_h0 (ec18004_2226_1_69.{ec_u} C A))) (ec18004_2226_1_90.{ec_u} C A ec_h0)))))))

@[reducible, expose] noncomputable def ec18004_2226_1_107.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{ec_u} C M

@[reducible, expose] noncomputable def ec18004_2226_1_108.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat.{ec_u} C M A fun (c : C) ↦ @AddMonoidWithOne.toNatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))

@[reducible, expose] noncomputable def ec18004_2226_1_109.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_77.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_77.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_77.{ec_u} C A ec_h1) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1) M) (ticket_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1) M) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1) M) (ticket_5 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1) M) (ticket_6 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1) M) (ticket_7 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1) M) (ticket_8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1) M) (ticket_9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1) M) (ticket_10 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1) M) (ticket_11 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1) M) (ticket_12 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1) M) (ticket_13 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1) M) (ticket_14 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1) M) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.mk.{ec_u} C M A ec_h0 ec_h1 ticket ticket_1 ticket_2 ticket_3 ticket_4 ticket_5 ticket_6 ticket_7 ticket_8 ticket_9 ticket_10 ticket_11 ticket_12 ticket_13 ((no_implicit_lambda% ticket_14))

@[reducible, expose] noncomputable def ec18004_2226_1_110.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_77.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_77.{ec_u} C A ec_h1) fun (c : C) ↦ @le_refl.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) (ec18004_2226_1_109.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_111.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_102.{ec_u} C A ec_h1) fun (c : C) (x x_1 x_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @le_trans.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) x x_1 x_2) (ec18004_2226_1_110.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_112.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_99.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @le_antisymm.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))) x x_1) (ec18004_2226_1_111.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_113.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_94.{ec_u} C A ec_h1) fun (c : C) ↦ @le_total.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)) (ec18004_2226_1_112.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_114.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_101.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @lt_iff_le_not_ge.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) x x_1) (ec18004_2226_1_113.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_115.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_96.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @min_eq_left.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1) (ec18004_2226_1_114.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_116.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_97.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (h : Not (@LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) x x_1)) ↦ @min_eq_right.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1 (@le_of_not_ge.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1 h)) (ec18004_2226_1_115.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_117.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_95.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @max_eq_right.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1) (ec18004_2226_1_116.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_118.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_98.{ec_u} C A ec_h1) fun (c : C) (x x_1 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (h : Not (@LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) x x_1)) ↦ @max_eq_left.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1 (@le_of_not_ge.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c) x x_1 h)) (ec18004_2226_1_117.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_119.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_120.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

@[reducible, expose] noncomputable def ec18004_2226_1_121.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h2 : ∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_86.{ec_u} C A ec_h0 ec_h1) fun (c : C) ↦ @zero_le_one.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_119.{ec_u} C A ec_h0 c))) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_119.{ec_u} C A ec_h0 c))))) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_120.{ec_u} C A ec_h1 c))) (@IsStrictOrderedRing.toZeroLEOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_119.{ec_u} C A ec_h0 c) (ec18004_2226_1_120.{ec_u} C A ec_h1 c) (ec_h2 c))) (ec18004_2226_1_118.{ec_u} C A ec_h0 ec_h1)

@[reducible, expose] noncomputable def ec18004_2226_1_122.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_123.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

@[reducible, expose] noncomputable def ec18004_2226_1_124.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Preorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_123.{ec_u} C A ec_h1 c)

@[reducible, expose] noncomputable def ec18004_2226_1_125.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h2 : ∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_103.{ec_u} C A ec_h0 ec_h1) fun (c : C) (x x_1 x_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (h : @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) x x_1) ↦ @add_le_add_left.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_122.{ec_u} C A ec_h0 c))) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_124.{ec_u} C A ec_h1 c)) (@IsOrderedAddMonoid.toAddRightMono.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_122.{ec_u} C A ec_h0 c)) (ec18004_2226_1_124.{ec_u} C A ec_h1 c) (@IsOrderedRing.toIsOrderedAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_122.{ec_u} C A ec_h0 c) (ec18004_2226_1_123.{ec_u} C A ec_h1 c) (@IsStrictOrderedRing.toIsOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_122.{ec_u} C A ec_h0 c) (ec18004_2226_1_123.{ec_u} C A ec_h1 c) (ec_h2 c)))) x x_1 h x_2) (ec18004_2226_1_121.{ec_u} C A ec_h0 ec_h1 ec_h2)

@[reducible, expose] noncomputable def ec18004_2226_1_126.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_127.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → AddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_126.{ec_u} C A ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_128.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_126.{ec_u} C A ec_h0 c))

@[reducible, expose] noncomputable def ec18004_2226_1_129.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

@[reducible, expose] noncomputable def ec18004_2226_1_130.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Preorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_129.{ec_u} C A ec_h1 c)

@[reducible, expose] noncomputable def ec18004_2226_1_131.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h2 : ∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_104.{ec_u} C A ec_h0 ec_h1) fun (c : C) (x x_1 x_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ (fun x_perm0 => @le_of_add_le_add_left.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_128.{ec_u} C A ec_h0 c) (@Preorder.toLE.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_130.{ec_u} C A ec_h1 c)) (@IsLeftCancelAdd.addLeftReflectLE_of_addLeftReflectLT.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_128.{ec_u} C A ec_h0 c) (@IsCancelAdd.toIsLeftCancelAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_128.{ec_u} C A ec_h0 c) (@IsOrderedCancelAddMonoid.toIsCancelAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_127.{ec_u} C A ec_h0 c) (ec18004_2226_1_129.{ec_u} C A ec_h1 c) (@IsStrictOrderedRing.toIsOrderedCancelAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_126.{ec_u} C A ec_h0 c) (ec18004_2226_1_129.{ec_u} C A ec_h1 c) (ec_h2 c)))) (ec18004_2226_1_129.{ec_u} C A ec_h1 c) (@contravariant_lt_of_covariant_le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (fun (x1 x2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_128.{ec_u} C A ec_h0 c)) x1 x2) (ec_h1 c) (@IsOrderedAddMonoid.toAddLeftMono.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_127.{ec_u} C A ec_h0 c) (ec18004_2226_1_130.{ec_u} C A ec_h1 c) (@IsOrderedRing.toIsOrderedAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_126.{ec_u} C A ec_h0 c) (ec18004_2226_1_129.{ec_u} C A ec_h1 c) (@IsStrictOrderedRing.toIsOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_126.{ec_u} C A ec_h0 c) (ec18004_2226_1_129.{ec_u} C A ec_h1 c) (ec_h2 c)))))) x x_1 x_2 x_perm0)) (ec18004_2226_1_125.{ec_u} C A ec_h0 ec_h1 ec_h2)

@[reducible, expose] noncomputable def ec18004_2226_1_132.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_133.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

@[reducible, expose] noncomputable def ec18004_2226_1_134.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h2 : ∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_106.{ec_u} C A ec_h0 ec_h1) fun (c : C) (x x_1 x_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (h : @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLT.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) x) (h' : @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Preorder.toLT.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))))) x_1 x_2) ↦ @mul_lt_mul_of_pos_left.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_132.{ec_u} C A ec_h0 c))) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_132.{ec_u} C A ec_h0 c))) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_133.{ec_u} C A ec_h1 c)) x x_1 x_2 (@IsStrictOrderedRing.toPosMulStrictMono.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_132.{ec_u} C A ec_h0 c) (ec18004_2226_1_133.{ec_u} C A ec_h1 c) (ec_h2 c)) h' h) (ec18004_2226_1_131.{ec_u} C A ec_h0 ec_h1 ec_h2)

@[reducible, expose] noncomputable def ec18004_2226_1_135.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_136.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

@[reducible, expose] noncomputable def ec18004_2226_1_137.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h2 : ∀ (c : C), @IsStrictOrderedRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_2226_1_100.{ec_u} C A ec_h0 ec_h1)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.OrderLaws.{ec_u} C M A ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_2226_1_105.{ec_u} C A ec_h0 ec_h1) fun (c : C) (x x_1 x_2 : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @mul_lt_mul_of_pos_right.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_135.{ec_u} C A ec_h0 c))) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_135.{ec_u} C A ec_h0 c))) (@PartialOrder.toPreorder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_136.{ec_u} C A ec_h1 c)) x_2 x x_1 (@IsStrictOrderedRing.toMulPosStrictMono.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_2226_1_135.{ec_u} C A ec_h0 c) (ec18004_2226_1_136.{ec_u} C A ec_h1 c) (ec_h2 c))) (ec18004_2226_1_134.{ec_u} C A ec_h0 ec_h1 ec_h2)

@[reducible, expose] noncomputable def ec18004_2226_1_138.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_2226_1_139.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → PartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h1 : (c : C) → LinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h1 c))))

variable (C)

@[reducible, expose] noncomputable def ec18004_2940_1_0.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_1.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_4.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_5.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2940_1_1.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_6.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2940_1_1.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_7 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible, expose] noncomputable def ec18004_2940_1_8 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec18004_2940_1_9 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000117000786001435) (instOfNatNat (nat_lit 1000117000786001435)))

@[reducible, expose] noncomputable def ec18004_2940_1_10.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_3.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_11 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408)))

@[reducible, expose] noncomputable def ec18004_2940_1_12.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_3.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_13 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000124000834001511) (instOfNatNat (nat_lit 1000124000834001511)))

@[reducible, expose] noncomputable def ec18004_2940_1_14 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible, expose] noncomputable def ec18004_2940_1_15.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_16 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec18004_2940_1_17 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec18004_2940_1_18 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))

@[reducible, expose] noncomputable def ec18004_2940_1_19.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_20.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_21.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_1.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_22.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_23.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_1.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_24.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_25.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_4.{ec_u} C (ec18004_2940_1_1.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_26.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_24.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_27.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_3.{ec_u} C (ec18004_2940_1_10.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_28.{ec_u} :
    (C : Type ec_u) → (c : C) → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instNatCast n

@[reducible, expose] noncomputable def ec18004_2940_1_29.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_30.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2940_1_25.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_31.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_3.{ec_u} C (ec18004_2940_1_12.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_32.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_33.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_34.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_2940_1_25.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_35.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_10.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_5.{ec_u} C (ec18004_2940_1_10.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_36.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec18004_2940_1_25.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_37.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_38.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_32.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_39.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_25.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_34.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_40.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_41.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_42.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_4.{ec_u} C (ec18004_2940_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_43.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_40.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_44.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_40.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_45.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2940_1_41.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2940_1_41.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_46.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2940_1_41.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_47.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instZero)

@[reducible, expose] noncomputable def ec18004_2940_1_48.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instOne)

@[reducible, expose] noncomputable def ec18004_2940_1_49.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec18004_2940_1_42.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_50.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2940_1_41.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_51.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2940_1_42.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_52.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_2940_1_42.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_53.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_2940_1_42.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_54.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_10.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_32.{ec_u} C (ec18004_2940_1_10.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_55.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_56.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_57.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_58.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_50.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_59.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_12.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (ec18004_2940_1_12.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_40.{ec_u} C (ec18004_2940_1_12.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_60.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_21.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_61.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_50.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_62.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_58.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_63.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_56.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_64.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_56.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_65.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_31.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (ec18004_2940_1_31.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_32.{ec_u} C (ec18004_2940_1_31.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_66.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_10.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_52.{ec_u} C (ec18004_2940_1_10.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_67.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_10.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_56.{ec_u} C (ec18004_2940_1_10.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_68.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_12.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_12.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_56.{ec_u} C (ec18004_2940_1_12.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_69.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_27.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_27.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_52.{ec_u} C (ec18004_2940_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_70.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_2940_1_31.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_31.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_52.{ec_u} C (ec18004_2940_1_31.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_71.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_26.{ec_u} C (ec18004_2940_1_35.{ec_u} C ec18004_2940_1_11 fun (x : C) ↦ Real.exp)

@[reducible, expose] noncomputable def ec18004_2940_1_72.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_26.{ec_u} C (ec18004_2940_1_35.{ec_u} C ec18004_2940_1_9 fun (x : C) ↦ Real.log)

@[reducible, expose] noncomputable def ec18004_2940_1_73.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_22.{ec_u} C ec18004_2940_1_16 (ec18004_2940_1_47.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_74.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_22.{ec_u} C ec18004_2940_1_8 (ec18004_2940_1_48.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_75.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_19.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_2940_1_5.{ec_u} C (ec18004_2940_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635)))) fun (x : C) ↦ Nat.succ)

@[reducible, expose] noncomputable def ec18004_2940_1_76.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_45.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec18004_2940_1_30.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_77.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_55.{ec_u} C (@ec18004_2940_1_30.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_78.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_38.{ec_u} C ec18004_2940_1_8 (ec18004_2940_1_48.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_79.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_38.{ec_u} C ec18004_2940_1_16 (ec18004_2940_1_47.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_80.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instSub) a b

@[reducible, expose] noncomputable def ec18004_2940_1_81.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instMul) a b

@[reducible, expose] noncomputable def ec18004_2940_1_82.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_43.{ec_u} C (ec18004_2940_1_54.{ec_u} C ec18004_2940_1_11 fun (x : C) ↦ Real.exp)

@[reducible, expose] noncomputable def ec18004_2940_1_83.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_2940_1_45.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec18004_2940_1_36.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_2940_1_21.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_84.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_55.{ec_u} C (@ec18004_2940_1_36.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_21.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_85.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_43.{ec_u} C (ec18004_2940_1_54.{ec_u} C ec18004_2940_1_9 fun (x : C) ↦ Real.log)

@[reducible, expose] noncomputable def ec18004_2940_1_86.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec18004_2940_1_16 (ec18004_2940_1_47.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_87.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_62.{ec_u} C (ec18004_2940_1_46.{ec_u} C (ec18004_2940_1_10.{ec_u} C) ec18004_2940_1_9 fun (x : C) ↦ Real.log)

@[reducible, expose] noncomputable def ec18004_2940_1_88.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_66.{ec_u} C ec18004_2940_1_9 fun (x : C) ↦ Real.log)

@[reducible, expose] noncomputable def ec18004_2940_1_89.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_66.{ec_u} C ec18004_2940_1_11 fun (x : C) ↦ Real.exp)

@[reducible, expose] noncomputable def ec18004_2940_1_90.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_43.{ec_u} C (ec18004_2940_1_54.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000767001420) (instOfNatNat (nat_lit 1000114000767001420)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Inv.inv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instInv a)

@[reducible, expose] noncomputable def ec18004_2940_1_91.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_43.{ec_u} C (ec18004_2940_1_54.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000119000788001423) (instOfNatNat (nat_lit 1000119000788001423)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instNeg a)

@[reducible, expose] noncomputable def ec18004_2940_1_92.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_85.{ec_u} C (ec18004_2940_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_93.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_82.{ec_u} C (ec18004_2940_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_94.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (ec18004_2940_1_12.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_59.{ec_u} C (ec18004_2940_1_65.{ec_u} C ec18004_2940_1_7 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLT a b)

@[reducible, expose] noncomputable def ec18004_2940_1_95.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (ec18004_2940_1_12.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_59.{ec_u} C (ec18004_2940_1_65.{ec_u} C ec18004_2940_1_14 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

@[reducible, expose] noncomputable def ec18004_2940_1_96.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_91.{ec_u} C (ec18004_2940_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_97.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_12.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_68.{ec_u} C (ec18004_2940_1_70.{ec_u} C ec18004_2940_1_14 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

@[reducible, expose] noncomputable def ec18004_2940_1_98.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_88.{ec_u} C (ec18004_2940_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_99.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_89.{ec_u} C (ec18004_2940_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_100.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_88.{ec_u} C (ec18004_2940_1_84.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_101.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_89.{ec_u} C (ec18004_2940_1_84.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_102.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_67.{ec_u} C (ec18004_2940_1_69.{ec_u} C ec18004_2940_1_17 (ec18004_2940_1_81.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_103.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_10.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_67.{ec_u} C (ec18004_2940_1_69.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instAdd) a b)

@[reducible, expose] noncomputable def ec18004_2940_1_104.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_20.{ec_u} C (ec18004_2940_1_72.{ec_u} C (ec18004_2940_1_73.{ec_u} C)) (ec18004_2940_1_73.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_105.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_20.{ec_u} C (ec18004_2940_1_71.{ec_u} C (ec18004_2940_1_73.{ec_u} C)) (ec18004_2940_1_74.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_106.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_20.{ec_u} C (ec18004_2940_1_72.{ec_u} C (ec18004_2940_1_74.{ec_u} C)) (ec18004_2940_1_73.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_2940_1_107.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_95.{ec_u} C (ec18004_2940_1_79.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_108.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_94.{ec_u} C (ec18004_2940_1_79.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_109.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_57.{ec_u} C (ec18004_2940_1_77.{ec_u} C) (ec18004_2940_1_86.{ec_u} C)) (ec18004_2940_1_49.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_110.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_37.{ec_u} C (ec18004_2940_1_85.{ec_u} C (ec18004_2940_1_93.{ec_u} C)) (ec18004_2940_1_60.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_111.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_2940_1_25.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_95.{ec_u} C (ec18004_2940_1_92.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_112.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_57.{ec_u} C (ec18004_2940_1_84.{ec_u} C) (ec18004_2940_1_86.{ec_u} C)) (ec18004_2940_1_49.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_113.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_29.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_108.{ec_u} C (ec18004_2940_1_60.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_114.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_42.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_51.{ec_u} C (ec18004_2940_1_63.{ec_u} C (ec18004_2940_1_97.{ec_u} C (ec18004_2940_1_84.{ec_u} C)) (ec18004_2940_1_77.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_115.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_37.{ec_u} C (ec18004_2940_1_85.{ec_u} C (ec18004_2940_1_96.{ec_u} C)) (ec18004_2940_1_92.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_2940_1_116.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_108.{ec_u} C (ec18004_2940_1_93.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_117.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_37.{ec_u} C (ec18004_2940_1_82.{ec_u} C (ec18004_2940_1_96.{ec_u} C)) (ec18004_2940_1_90.{ec_u} C (ec18004_2940_1_93.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_118.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_37.{ec_u} C (ec18004_2940_1_85.{ec_u} C (ec18004_2940_1_90.{ec_u} C (ec18004_2940_1_60.{ec_u} C))) (ec18004_2940_1_91.{ec_u} C (ec18004_2940_1_92.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_119.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec18004_2940_1_1.{ec_u} C) (@ec18004_2940_1_24.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec18004_2940_1_24.{ec_u} C (ec18004_2940_1_12.{ec_u} C) (ec18004_2940_1_5.{ec_u} C (ec18004_2940_1_31.{ec_u} C) ec18004_2940_1_7 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLT a b) (ec18004_2940_1_71.{ec_u} C (ec18004_2940_1_74.{ec_u} C))) (@ec18004_2940_1_19.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_5.{ec_u} C (ec18004_2940_1_15.{ec_u} C) ec18004_2940_1_18 (ec18004_2940_1_28.{ec_u} C)) (ec18004_2940_1_75.{ec_u} C (ec18004_2940_1_75.{ec_u} C (ec18004_2940_1_75.{ec_u} C (ec18004_2940_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec18004_2940_1_16 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instMulZeroClass))))))))

@[reducible, expose] noncomputable def ec18004_2940_1_120.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_113.{ec_u} C (ec18004_2940_1_37.{ec_u} C (ec18004_2940_1_82.{ec_u} C (ec18004_2940_1_92.{ec_u} C)) (ec18004_2940_1_60.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_121.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_29.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_95.{ec_u} C (ec18004_2940_1_78.{ec_u} C)) (ec18004_2940_1_60.{ec_u} C))) (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_107.{ec_u} C (ec18004_2940_1_92.{ec_u} C))))

@[reducible, expose] noncomputable def ec18004_2940_1_122.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_29.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_94.{ec_u} C (ec18004_2940_1_78.{ec_u} C)) (ec18004_2940_1_60.{ec_u} C))) (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_108.{ec_u} C (ec18004_2940_1_92.{ec_u} C))))

@[reducible, expose] noncomputable def ec18004_2940_1_123.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_113.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_111.{ec_u} C (ec18004_2940_1_43.{ec_u} C (@ec18004_2940_1_40.{ec_u} C (ec18004_2940_1_10.{ec_u} C) (ec18004_2940_1_32.{ec_u} C (ec18004_2940_1_27.{ec_u} C) ec18004_2940_1_13 (ec18004_2940_1_80.{ec_u} C)) (ec18004_2940_1_60.{ec_u} C)) (ec18004_2940_1_78.{ec_u} C)))))

@[reducible, expose] noncomputable def ec18004_2940_1_124.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_39.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff.{ec_u} C (ec18004_2940_1_42.{ec_u} C) (ec18004_2940_1_51.{ec_u} C (ec18004_2940_1_63.{ec_u} C (ec18004_2940_1_97.{ec_u} C (ec18004_2940_1_101.{ec_u} C)) (ec18004_2940_1_99.{ec_u} C))) (ec18004_2940_1_114.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_2940_1_125.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_29.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_107.{ec_u} C (ec18004_2940_1_60.{ec_u} C))) (ec18004_2940_1_29.{ec_u} C (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_44.{ec_u} C (ec18004_2940_1_95.{ec_u} C (ec18004_2940_1_60.{ec_u} C)) (ec18004_2940_1_78.{ec_u} C))) (ec18004_2940_1_33.{ec_u} C (ec18004_2940_1_111.{ec_u} C (ec18004_2940_1_79.{ec_u} C)))))

@[reducible, expose] noncomputable def ec18004_2940_1_126.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_39.{ec_u} C (ec18004_2940_1_57.{ec_u} C (ec18004_2940_1_89.{ec_u} C (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_103.{ec_u} C (ec18004_2940_1_84.{ec_u} C)) (ec18004_2940_1_77.{ec_u} C))) (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_102.{ec_u} C (ec18004_2940_1_101.{ec_u} C)) (ec18004_2940_1_99.{ec_u} C))))

@[reducible, expose] noncomputable def ec18004_2940_1_127.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (@ec18004_2940_1_34.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_2940_1_41.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec18004_2940_1_87.{ec_u} C (ec18004_2940_1_61.{ec_u} C (@ec18004_2940_1_58.{ec_u} C (ec18004_2940_1_15.{ec_u} C) (ec18004_2940_1_46.{ec_u} C (ec18004_2940_1_3.{ec_u} C (ec18004_2940_1_15.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))) fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (k : Nat) ↦ @HPow.hPow.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHPow.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Nat (@NPow.toPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@Monoid.toNPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instMonoid))) a k) (ec18004_2940_1_83.{ec_u} C)) (ec18004_2940_1_76.{ec_u} C))) (ec18004_2940_1_62.{ec_u} C (@ec18004_2940_1_58.{ec_u} C (ec18004_2940_1_10.{ec_u} C) (ec18004_2940_1_46.{ec_u} C (ec18004_2940_1_27.{ec_u} C) ec18004_2940_1_17 (ec18004_2940_1_81.{ec_u} C)) (ec18004_2940_1_61.{ec_u} C (ec18004_2940_1_46.{ec_u} C (ec18004_2940_1_15.{ec_u} C) ec18004_2940_1_18 (ec18004_2940_1_28.{ec_u} C)) (ec18004_2940_1_76.{ec_u} C))) (ec18004_2940_1_87.{ec_u} C (ec18004_2940_1_83.{ec_u} C)))))

@[reducible, expose] noncomputable def ec18004_2940_1_128.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_39.{ec_u} C (ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_51.{ec_u} C (ec18004_2940_1_63.{ec_u} C (ec18004_2940_1_68.{ec_u} C (ec18004_2940_1_70.{ec_u} C ec18004_2940_1_7 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLT a b) (ec18004_2940_1_86.{ec_u} C)) (ec18004_2940_1_84.{ec_u} C))) (ec18004_2940_1_53.{ec_u} C (ec18004_2940_1_114.{ec_u} C) (ec18004_2940_1_51.{ec_u} C (ec18004_2940_1_63.{ec_u} C (ec18004_2940_1_97.{ec_u} C (ec18004_2940_1_100.{ec_u} C)) (ec18004_2940_1_98.{ec_u} C))))))

@[reducible, expose] noncomputable def ec18004_2940_1_129.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_39.{ec_u} C (ec18004_2940_1_112.{ec_u} C (ec18004_2940_1_109.{ec_u} C (ec18004_2940_1_57.{ec_u} C (ec18004_2940_1_88.{ec_u} C (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_102.{ec_u} C (ec18004_2940_1_84.{ec_u} C)) (ec18004_2940_1_77.{ec_u} C))) (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_103.{ec_u} C (ec18004_2940_1_100.{ec_u} C)) (ec18004_2940_1_98.{ec_u} C))))))

@[reducible, expose] noncomputable def ec18004_2940_1_130.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_2940_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_2940_1_23.{ec_u} C (ec18004_2940_1_39.{ec_u} C (ec18004_2940_1_112.{ec_u} C (ec18004_2940_1_109.{ec_u} C (ec18004_2940_1_57.{ec_u} C (ec18004_2940_1_88.{ec_u} C (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_67.{ec_u} C (ec18004_2940_1_69.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@DivInvMonoid.toDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instDivInvMonoid)) a b) (ec18004_2940_1_84.{ec_u} C)) (ec18004_2940_1_77.{ec_u} C))) (ec18004_2940_1_64.{ec_u} C (ec18004_2940_1_67.{ec_u} C (ec18004_2940_1_69.{ec_u} C ec18004_2940_1_13 (ec18004_2940_1_80.{ec_u} C)) (ec18004_2940_1_100.{ec_u} C)) (ec18004_2940_1_98.{ec_u} C))))))

@[reducible, expose] noncomputable def ec18004_2940_1_131.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.log.{ec_u} C M

@[reducible, expose] noncomputable def ec18004_2940_1_132.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.exp.{ec_u} C M

@[reducible, expose] noncomputable def ec18004_2940_1_133.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (x : Nat) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) x → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M)

@[reducible, expose] noncomputable def ec18004_2940_1_134.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec18004_2940_1_133.{ec_u} C M (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instOne))

@[reducible, expose] noncomputable def ec18004_2940_1_135.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec18004_2940_1_133.{ec_u} C M (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instZero))

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Quotation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quoting standard data

Represent a standard input in the model by a numeral and one fixed decoding
symbol, uniformly over the possible inputs.
-/

section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

section

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[reducible] instance : Named ℕ := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000119000784001424) (instOfNatNat (nat_lit 1000119000784001424))))⟩

end

namespace ManySortedModel

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

section

universe u

namespace OAI.NumberTheory.Transcendence

namespace GA

section

end

namespace Hom

variable {A B C D : GA}

lemma map_smul (φ : Hom A B) (r : A.deg0) (x : A) :
    φ.f (r • x) = φ.f0 r • φ.f x := map_mul φ.f (r : A) x

lemma component_smul (φ : Hom A B) (i : ℤ) (r : A.deg0) (x : A.Piece i) :
    φ.component i (r • x) = φ.f0 r • φ.component i x := GA.Piece.ext (φ.map_smul r x)

end Hom

namespace IsD

variable {A : GA} {d : A →+ A}

lemma d_d_mul (h : A.IsD d) (x y : A) :
    d (d (x * y)) = d (d x) * y + x * d (d y) := by
  rw [h.d_mul, map_add, h.d_mul, h.d_mul, h.d_sign, A.sign_sign,
    neg_mul, add_assoc, add_neg_cancel_left]

end IsD
end GA

/-- Equip with differential from checked derivation rules and d² = 0. -/
abbrev GA.IsD.cdga {A : GA} {d : A →+ A} (h : A.IsD d) (h' : ∀ x, d (d x) = 0) :
    CDGA where
  toGA := A
  d := d
  d_d := h'
  __ := h

namespace CDGA

end CDGA

/-! ## Rings concentrated in degree zero, and their adjunctions -/

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Eps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_deg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem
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

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

namespace Jet

open Eps
variable {A : GA} {R : Type*} [CommRing R] (J : Jet R A)

lemma push_mul (x y : R) :
    up A (J.δ (x * y)) = J.push x • up A (J.δ y) + J.push y • up A (J.δ x) := by
  ext
  · simp [J.δ_mul, GA.deg0_smul]
  · simp [GA.deg0_smul]
    rw [skew, neg_add_cancel]

lemma push_chain {ι : Type*} [Fintype ι] {u : R} {x du : ι → R}
    (hu : J.δ u = ∑ i, J.base (du i) • J.δ (x i))
    (h : ι → ι → R) (hs : ∀ i j, h i j = h j i)
    (hd : ∀ i, J.δ (du i) = ∑ j, J.base (h i j) • J.δ (x j)) :
    up A (J.δ u) = ∑ i, J.push (du i) • up A (J.δ (x i)) := by
  ext
  · simp [hu, GA.deg0_smul]
  · simp [GA.deg0_smul, hd, Finset.sum_mul, mul_assoc]
    symm
    rw [← Finset.sum_product _ _ (fun p =>
      (J.base (h p.1 p.2) : A) * ((J.δ (x p.2) : A) * J.δ (x p.1)))]
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      simp only [Prod.swap_prod_mk]
      rw [hs i j, skew, mul_neg, neg_add_cancel]
    · rintro ⟨i, j⟩ hn e
      have hij : j = i := congrArg Prod.fst e
      subst j
      apply hn
      simp [A.mul_self_odd odd_one (J.δ (x i)).property]
    · simp
    · exact Prod.swap_swap

end Jet

end OAI.NumberTheory.Transcendence.GA
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Exterior
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior algebra as a weak graded ring

Strict graded commutativity; GA universal property;
comparison with exterior powers as individual pieces.
See `GA.Exterior` and its namespace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GA

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

namespace Exterior

variable {R M}

variable (R M)

variable {R M} {i : ℤ}

variable (R M)

lemma ι_injective : Function.Injective (ι R : M → _) :=
  ExteriorAlgebra.ι_leftInverse.injective

/-! ## Universal property -/

/-! ## Functoriality -/

/-! ## Directness of the grading -/

/-! ## Surjectivity and isomorphisms -/

end Exterior
end OAI.NumberTheory.Transcendence.GA
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

namespace Site

variable {S : Site} {p : S.pt} {U V : S.Obj}
/-- Predicate holds near a point of a chart. -/
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)

namespace Near

variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}

theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩

theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, g ≫ f, by simp, by simpa⟩


theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩

theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)

end Near
end Site
namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e

/-- Binary product. -/
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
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

lemma specializes_support_map (x : X.pt A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _

end pt

end Scheme

/-! ## Raw coordinates for spectra -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Line
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-! ## Spec of a polynomial ring -/

namespace Sp

variable {R A : Type} [CommRing R] [CommRing A] {X : Scheme.{0}}

@[reassoc] lemma map_poly_C (f : R →+* A) :
    map (Polynomial.mapRingHom f) ≫ map Polynomial.C =
    map Polynomial.C ≫ map f := by
  rw [← map_comp, ← map_comp]
  congr 1
  ext a : 1
  exact Polynomial.map_C ..

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

variable {I J K : Ideal R}

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma le_quotBy : I ≤ I.quotBy J :=
  le_quotBy_iff.mpr mul_le_left

lemma quotBy_mono {I' J' : Ideal R} (h : I ≤ I') (h' : J' ≤ J) :
    I.quotBy J ≤ I'.quotBy J' :=
  le_quotBy_iff.mpr ((mul_mono le_rfl h').trans (quotBy_mul_le.trans h))

variable (I J K)

lemma quotBy_top : I.quotBy ⊤ = I :=
  le_antisymm (by simpa using (quotBy_mul_le (I := I) (J := ⊤))) le_quotBy

end Ideal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Prelog
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pre-log structures

Root API for log differential forms. Multiplicative notation throughout.
`Prelog A` bundles a commutative monoid mapping to a given ring `A`.
`Prelog.IsLog` says units lift uniquely (no integrality assumptions implicit).
`Prelog.Hom P Q f` is a map over a given ring hom `f`; `.map` is the monoid map.

`PLRing`, `PLRing.Hom` are wrappers also bundling the ring component.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

def trivHom (Q : Prelog B) (f : A →+* B) : Hom (triv A) Q f :=
  ⟨1, fun _ => by simp [triv]⟩

end Prelog

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Diff
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

variable {D} {δ : A → N} {τ : P.M → N}
section

lemma omega_ext {g g' : D.Omega →ₛₗ[f] N}
    (dx : ∀ x, g (D.dx x) = g' (D.dx x))
    (dlog : ∀ x, g (D.dlog x) = g' (D.dlog x)) : g = g' := by
  refine LinearMap.ext fun w => omega_induction w dx dlog ?_ ?_
  · intro _ _ h k; rw [map_add, map_add, h, k]
  · intro _ _ h; rw [g.map_smulₛₗ, g'.map_smulₛₗ, h]

variable (D)

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma of_raw
    (c : ∀ x, D.const x → E.const (f x))
    (l : ∀ x, D.logConst x → E.logConst (φ.map x))
    (ch : ∀ n u x du, D.chain n u x du → E.chain n (f u) (f ∘ x) (f ∘ du)) :
    D.Allows E φ where
  const a := E.dx_const (c _ a)
  logConst a := E.dlog_const (l _ a)
  chain a := E.dx_chain (ch _ _ _ _ a)

end Allows

/-! ## Basic presentations -/

end

end Diff

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Ordinary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary and logarithmic parts of derivations

We split `D.IsDeriv` into the ordinary derivation condition (including
any chain rules in force), a compatible logarithmic part, and vanishing
on log constants. The compatible logarithmic parts for a given ordinary
derivation are maps into an auxiliary log structure. In particular they
extend uniquely across strict maps.

We also provide API simplifying the case of trivial prelog.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog A} {Q : Prelog B} {D : Diff P}
variable {f : A →+* B} {g : B →+* C}

/-- Keep only the ordinary (not logarithmic) data. -/
def ordinary (D : Diff P) : Diff (triv A) where
  const := D.const
  logConst _ := False
  chain := D.chain
  dd := D.dd

lemma ordinary_allows (D : Diff P) :
    D.ordinary.Allows D (trivHom P (RingHom.id A)) :=
  .of_raw (fun _ h => h) (fun _ => False.elim) (fun _ _ _ _ h => h)

@[simp] lemma triv_dlog (D : Diff (triv A)) (m) : D.dlog m = 0 := D.dlog_one

section

variable {N : Type*} [AddCommGroup N] [Module B N]

lemma triv_ext {D : Diff (triv A)} {u v : D.Omega →ₛₗ[f] N}
    (h : ∀ x, u (D.dx x) = v (D.dx x)) : u = v :=
  omega_ext h (by simp)

@[elab_as_elim]
lemma triv_induction {D : Diff (triv A)} {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w :=
  omega_induction w dx (fun _ => by simpa using dx 0) add smul

structure IsOrd (D : Diff P) (f : A →+* B) (δ : A → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  const {x} : D.const x → δ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/-- Compatible log part; ignores additional relations. -/
structure LogPart (P : Prelog A) (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x

variable {δ : A → N} {τ : P.M → N}

lemma IsOrd.combine (h : D.IsOrd f δ) (l : LogPart P f δ τ)
    (e : ∀ x, D.logConst x → τ x = 0) : D.IsDeriv f δ τ :=
  ⟨h.add,h.mul,l.mul,l.α,h.const,e _,h.chain⟩

lemma IsDeriv.isOrd (h : D.IsDeriv f δ τ) : D.IsOrd f δ :=
  ⟨h.add,h.mul,h.const,h.chain⟩

lemma IsDeriv.logPart (h : D.IsDeriv f δ τ) : LogPart P f δ τ :=
  ⟨h.log_mul,h.α⟩

lemma IsOrd.one (h : D.IsOrd f δ) : δ 1 = 0 := by simpa using h.mul 1 1

lemma LogPart.triv (f : A →+* B) (h : δ 1 = 0) :
    LogPart (triv A) f δ (fun _ => 0) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ => h.trans (smul_zero _).symm⟩

lemma LogPart.one (h : LogPart P f δ τ) : τ 1 = 0 := by simpa using h.mul 1 1

lemma IsOrd.triv {D : Diff (triv A)} (h : D.IsOrd f δ) :
    D.IsDeriv f δ (fun _ => 0) :=
  h.combine (.triv f h.one) (fun _ _ => rfl)

lemma ordinary_isOrd : D.ordinary.IsOrd f δ ↔ D.IsOrd f δ :=
  ⟨fun h => ⟨h.add,h.mul,h.const,h.chain⟩, fun h => ⟨h.add,h.mul,h.const,h.chain⟩⟩

lemma IsOrd.ordinary (h : D.IsOrd f δ) :
    D.ordinary.IsDeriv f δ (fun _ => 0) :=
  (ordinary_isOrd.mpr h).triv

namespace IsOrd

open Multiplicative

def graphSubmonoid (h : D.IsOrd f δ) : Submonoid (A × Multiplicative N) where
  carrier := {x | δ x.1 = f x.1 • toAdd x.2}
  one_mem' := by simpa using h.one
  mul_mem' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ha hb
    change δ x = _ at ha
    change δ y = _ at hb
    change δ (x*y) = f (x*y) • (toAdd a + toAdd b)
    rw [h.mul, ha, hb, smul_add, map_mul, ← mul_smul, ← mul_smul, mul_comm (f y), add_comm]

abbrev graph (h : D.IsOrd f δ) : Prelog A where
  M := h.graphSubmonoid
  α := (MonoidHom.fst ..).comp h.graphSubmonoid.subtype

lemma graph_isLog (h : D.IsOrd f δ) : h.graph.IsLog := by
  intro u
  let w := f (↑u⁻¹) • δ u
  have : δ u = f u • w := by simp [w, ← mul_smul, ← map_mul]
  refine ⟨⟨(u, ofAdd w),this⟩,rfl,?_⟩
  rintro ⟨⟨x,a⟩,ha⟩ e
  change x = u at e
  subst x
  change δ u = f u • toAdd a at ha
  have e : w = toAdd a := by simp [w, ha, ← mul_smul, ← map_mul]
  exact Subtype.ext (Prod.ext rfl (congrArg ofAdd e.symm))

end IsOrd

end

section

variable {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N} {τ : Q.M → N}

namespace IsOrd

open Multiplicative

variable {E : Diff Q} {σ : P.M → N}

def graphHom (h : E.IsOrd g δ)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    P.Hom h.graph f where
  map := {
    toFun := fun x => ⟨(f (P.α x), ofAdd (σ x)), l.α x⟩
    map_one' := Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd l.one)
    map_mul' := fun _ _ => Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd (l.mul _ _)) }
  comm _ := rfl

lemma graphPart (h : E.IsOrd g δ) (k : Q.Hom h.graph (RingHom.id B)) :
    LogPart Q g δ (fun x => toAdd (k.map x).val.2) where
  mul _ _ := by rw [map_mul]; rfl
  α x := by
    have e : (k.map x).val.1 = Q.α x := k.comm x
    rw [← e]
    exact (k.map x).property

lemma exists_logPart (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    ∃ τ, LogPart Q g δ τ ∧ ∀ x, τ (φ.map x) = σ x := by
  refine ⟨_,h.graphPart (s.desc h.graph_isLog (RingHom.id B) (h.graphHom l)), ?_⟩
  intro x
  dsimp only
  rw [s.desc_apply]
  rfl

lemma logPart_ext (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    {τ₁ τ₂ : Q.M → N} (l₁ : LogPart Q g δ τ₁) (l₂ : LogPart Q g δ τ₂)
    (e : ∀ x, τ₁ (φ.map x) = τ₂ (φ.map x)) : τ₁ = τ₂ := by
  have k : h.graphHom (f := RingHom.id B) l₁ = h.graphHom (f := RingHom.id B) l₂ :=
    s.ext h.graph_isLog (fun x => Subtype.ext <| Prod.ext rfl <| congrArg ofAdd (e x))
  funext x
  exact congrArg (fun j : Q.Hom h.graph (RingHom.id B) => toAdd (Prelog.Hom.map j x).val.2) k

end IsOrd

lemma IsDeriv.log_ext {E : Diff Q} {δ' : B → N} {τ' : Q.M → N}
    (d : E.IsDeriv g δ τ) (d' : E.IsDeriv g δ' τ') {φ : P.Hom Q f}
    (s : φ.IsStrict) (e : ∀ x, δ x = δ' x) (l : ∀ x, τ (φ.map x) = τ' (φ.map x)) :
    τ = τ' := by
  cases funext e
  exact d.isOrd.logPart_ext s d.logPart d'.logPart l

lemma omega_ext_strict {E : Diff Q} {u v : E.Omega →ₛₗ[g] N}
    {φ : P.Hom Q f} (s : φ.IsStrict) (dx : ∀ x, u (E.dx x) = v (E.dx x))
    (l : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v :=
  omega_ext dx (congrFun ((E.isDeriv.map u).log_ext (E.isDeriv.map v) s dx l))

end

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary and strict relative differentials

The ordinary part of `Diff.rel` identifies with Kähler differentials.
For strict prelog maps, all relative differentials are ordinary.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open KaehlerDifferential Function

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

section
variable {f : A →+* B} {φ : P.Hom Q f}

/-- An ordinary relative derivation admits a log enhancement in the strict case. -/
lemma IsOrd.rel_lift {C : Type*} [CommRing C] {g : B →+* C}
    {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N}
    (d : (rel φ).IsOrd g δ) (s : φ.IsStrict) :
    ∃ τ, (rel φ).IsDeriv g δ τ := by
  have l : LogPart P (g.comp f) (fun x => δ (f x)) (fun _ => 0) :=
    ⟨fun _ _ => (add_zero _).symm,fun x => (d.const ⟨_,rfl⟩).trans (smul_zero _).symm⟩
  obtain ⟨τ,h,h0⟩ := d.exists_logPart s l
  exact ⟨τ,d.combine h (by rintro _ ⟨x,rfl⟩; exact h0 x)⟩

/-- For a strict map, all relative differentials are ordinary. -/
lemma rel_ordinary_bijective (s : φ.IsStrict) :
    Bijective (rel φ).ordinary_allows.omegaMap := by
  obtain ⟨τ,d⟩ := (ordinary_isOrd.mp (rel φ).ordinary.isDeriv.isOrd).rel_lift s
  have e₁ : d.lift.comp (rel φ).ordinary_allows.omegaMap = .id :=
    triv_ext (by simp)
  have e₂ : (rel φ).ordinary_allows.omegaMap.comp d.lift = .id :=
    omega_ext_strict s (by simp) (by simp)
  have li : LeftInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₁
  have ri : RightInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₂
  exact ⟨li.injective,ri.surjective⟩

end

section

variable [Algebra A B]

/-- From Kähler to any differentials where the given base is constant. -/
lemma exists_ofKaehler {E : Diff Q} (h : ∀ x, E.dx (algebraMap A B x) = 0) :
    ∃ L : Ω[B⁄A] →ₗ[B] E.Omega, ∀ x, L (D A B x) = E.dx x := by
  let := Module.compHom E.Omega (algebraMap A B)
  have : IsScalarTower A B E.Omega := .of_algebraMap_smul fun _ _ => rfl
  let δ : Derivation A B E.Omega :=
    Derivation.mk' { E.dx with
      map_smul' := fun a x => show E.dx (a • x) = algebraMap A B a • E.dx x by
        rw [Algebra.smul_def, dx_mul, h, smul_zero, add_zero] }
      E.dx_mul
  exact ⟨δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D⟩

variable (φ : P.Hom Q (algebraMap A B))

lemma relKaehler_isOrd : (rel φ).IsOrd (RingHom.id B) (D A B) where
  add := map_add _
  mul := (D A B).leibniz
  const := by rintro _ ⟨x,rfl⟩; simp
  chain := False.elim

lemma exists_ordEquiv :
    ∃ e : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega, ∀ x, e (D A B x) = (rel φ).ordinary.dx x := by
  obtain ⟨L,h⟩ := exists_ofKaehler (fun x => (rel φ).ordinary.dx_const ⟨x,rfl⟩)
  have d := (relKaehler_isOrd φ).ordinary
  refine ⟨.ofLinearMap L d.lift ?_ ?_,h⟩
  · exact triv_ext (by simp [h])
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change d.lift (L (D A B x)) = _
    rw [h, d.lift_dx]; rfl

/-- Kähler differentials identify with ordinary relative differentials. -/
def ordEquiv : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega :=
  (exists_ordEquiv φ).choose

@[simp] lemma ordEquiv_D (x) : ordEquiv φ (D A B x) = (rel φ).ordinary.dx x :=
  (exists_ordEquiv φ).choose_spec _

@[simp] lemma ordEquiv_symm_dx (x) : (ordEquiv φ).symm ((rel φ).ordinary.dx x) = D A B x :=
  (ordEquiv φ).symm_apply_eq.mpr (ordEquiv_D φ x).symm

/-- Kähler differentials map to relative differentials. -/
def toRel : Ω[B⁄A] →ₗ[B] (rel φ).Omega :=
  (rel φ).ordinary_allows.omegaMap.comp (ordEquiv φ).toLinearMap

@[simp] lemma toRel_D (x) : toRel φ (D A B x) = (rel φ).dx x := by simp [toRel]

variable {φ} (s : φ.IsStrict)

lemma toRel_bijective (s : φ.IsStrict) : Bijective (toRel φ) :=
  (rel_ordinary_bijective s).comp (ordEquiv φ).bijective

/-- Kähler differentials identify with relative differentials in the strict case. -/
def relEquiv (s : φ.IsStrict) : Ω[B⁄A] ≃ₗ[B] (rel φ).Omega :=
  .ofBijective _ (toRel_bijective s)

@[simp] lemma relEquiv_D (x) : relEquiv s (D A B x) = (rel φ).dx x := toRel_D φ x

@[simp] lemma relEquiv_symm_dx (x) : (relEquiv s).symm ((rel φ).dx x) = D A B x :=
  (relEquiv s).symm_apply_eq.mpr (relEquiv_D s x).symm

end

end OAI.NumberTheory.Transcendence.Diff
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

variable {R : RingSh S}

instance instCoeFunPairingForallLinearMapStalkIdStalk {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

variable {f : Geom X Y} {g : Geom Y Z}

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

namespace RingSh.Map

variable (φ : Map f S R)

abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme.pt

variable {x : X.pt A} {s t : X.Raw} {a b : A}

lemma reads_of_reg [IsLocalRing A] (x : X.pt A) (h : X.RegAt x.support s) :
    x.Reads s (x.eval s) := by
  obtain ⟨u, hm, hu⟩ := h.exists_regOn
  obtain ⟨a, ha⟩ := x.exists_reads_of_reg
    fun y => hu _ ((x.specializes_support y).mem_open u.isOpen hm)
  rwa [ha.eval]

end Scheme.pt

/-! ## Affine point dictionary -/

attribute [instance] AChart.finite AChart.dec

/-! ## Generation and existence -/

/-! ## Localization -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_SFT
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency.types false in
instance : IsZariskiLocalAtTarget @IsSFT := by
  rw [isSFT_eq]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT f] : IsSFT (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @IsSFT) f g inferInstance

namespace SFT

end SFT

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_LocalYoneda
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local-point tests

* In SFT over a locally Noetherian scheme, points valued in local rings
  fully faithfully embed into presheaves, if tested naturally against all
  maps (not just local homomorphisms). See `SFT.Hom.ofLocalPt`.

  Idea: spread the operation on a single stalk point to a neighborhood.
  After shrinking so the stalk is schematically dense in the neighborhood,
  agrees on all local points there by separatedness.

* Isomorphisms among qc or lfp maps, and certain other properties, can be tested on local points.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X Y Z S : Scheme.{u}}

/-! ## Separated target and dense maps -/


lemma ext_of_dense {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s] (w : f ≫ s = g ≫ s)
    (p : Z ⟶ X) [IsSchemeTheoreticallyDominant p] (e : p ≫ f = p ≫ g) : f = g := by
  let i := pullback.lift f g w
  let d := pullback.diagonal s
  have w' : p ≫ i = (p ≫ f) ≫ d := by
    apply pullback.hom_ext <;> simp [i, d, pullback.lift_fst, pullback.lift_snd, e]
  have := IsSchemeTheoreticallyDominant.of_precomp (pullback.lift _ _ w') (pullback.fst i d)
    (by rw [pullback.lift_fst]; infer_instance)
  have := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (pullback.fst i d).ker_eq_bot
  rw [← cancel_epi (pullback.fst i d)]
  have e₁ := pullback.condition_assoc (f := i) (g := d) (pullback.fst s s)
  have e₂ := pullback.condition_assoc (f := i) (g := d) (pullback.snd s s)
  simp only [i, d, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd] at e₁ e₂
  exact e₁.trans e₂.symm


/-! ## Local Yoneda -/

instance instFlatHomOsPtOs (x : X) : Flat (X.ptOs x).hom := flat_fromSpecStalk x

/-! ## Open immersion test -/

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

/-! ## Affine morphisms and affine space -/

instance instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite [Finite ι] : IsQuasiProjective (𝔸(ι; S) ↘ S) := by
  classical
  let i : Option ι := none
  let e : { j // j ≠ i } ≃ ι :=
    (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e S) := by
    refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
    · have h₁ := (AffineSpace.reindex_comp (TypeCat.ofHom e.symm) (TypeCat.ofHom e) S).symm
      exact h₁.trans ((congrArg (fun f : ι → ι => AffineSpace.reindex f S)
        (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id S))
    · have h₂ := (AffineSpace.reindex_comp (TypeCat.ofHom e) (TypeCat.ofHom e.symm) S).symm
      exact h₂.trans ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f S)
        (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id S))
  let h := AffineSpace.reindex e S ≫ PSpace.ofAffine S i
  have hw : h ≫ prod.fst = 𝔸(ι; S) ↘ S := by simp [h]
  have : IsOpenImmersion h := by unfold h; infer_instance
  refine ⟨⟨Option ι, inferInstance, h ≫ prod.snd, ?_⟩, inferInstance⟩
  rw [← hw, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  infer_instance

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_StalkInstances
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalk instances -/

section

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}}

instance instIsNoetherianRingOsOfIsLocallyNoetherian (x : X) [IsLocallyNoetherian X] : IsNoetherianRing (X.Os x) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))

instance instIsReducedOsOfIsReduced (x : X) [IsReduced X] : _root_.IsReduced (X.Os x) :=
  inferInstanceAs (_root_.IsReduced (X.presheaf.stalk x))

instance instIsDomainOsOfIsIntegral (x : X) [IsIntegral X] : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Regular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

section
noncomputable section

open IsLocalRing

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

variable {R} {S : Type*} [CommRing S] [IsRegularLocalRing S]

lemma injective_of_embeddingDim_le (f : R →+* S) (hf : Function.Surjective f)
    (h : embeddingDim R ≤ embeddingDim S) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra hne
  have := isDomain R
  have g := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hx
  rw [dim_eq, dim_eq] at g
  have : embeddingDim S + 1 ≤ embeddingDim R := by exact_mod_cast g
  omega

lemma ker_eq_span {ι : Type*} [Finite ι] (f : R →+* S) (hf : Function.Surjective f)
    (x : ι → maximalIdeal R) (hx : ∀ i, f (x i) = 0)
    (hli : LinearIndependent (ResidueField R) (fun i => jet R (x i)))
    (hc : Nat.card ι = (RingHom.ker f).cotangentRank) :
    RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) := by
  let J := Ideal.span (Set.range fun i => (x i).val)
  have hle : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have : IsRegularLocalRing (R ⧸ J) := quotient_span x hli
  let g := Ideal.Quotient.lift J f hle
  have hg : Function.Surjective g := by
    rintro y
    obtain ⟨a,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk J a,rfl⟩
  let := Fintype.ofFinite ι
  have hd : embeddingDim (R ⧸ J) = embeddingDim S := by
    have e : J.cotangentRank = (RingHom.ker f).cotangentRank := by
      rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hli,
        ← Nat.card_eq_fintype_card, hc]
    have h₁ := embeddingDim_eq f hf
    have h₂ := embeddingDim_quotient J
    omega
  refine le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
  exact injective_of_embeddingDim_le g hg hd.le (ha.trans (map_zero g).symm)

end IsRegularLocalRing
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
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

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [OAI.ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p

/-- Multivariate Taylor formula. -/
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

end Taylor

section Translate

variable (a b : σ → R)

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial
end
end
end


