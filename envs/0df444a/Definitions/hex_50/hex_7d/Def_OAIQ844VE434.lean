-- Prove2me | Definitions.hex_50.hex_7d.Def_OAIQ844VE434
-- name    : OAIQ844VE434
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:38:39.009687+00:00
-- url     : https://prove2.me/theorems/507dc72a-2e48-5610-aa56-1ae0595a36dc
-- title:
--   Definitions bundle OAIQ844VE434 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 149 declarations of OpenAI's Lean: 126 definitions and 23 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ready`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1828`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_2`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_24`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_35`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_6`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_60`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_69`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_75`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_95`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_98`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6866`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6870`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6881`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6893`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6896`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6905`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_6913` and 86 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_CutSolver_Existence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/CutSolver/Existence.lean), [`EffectiveVojta_CutSolver_Properness`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/CutSolver/Properness.lean), [`EffectiveVojta_Jacobian_DerivativeDiscrepancy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeDiscrepancy.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_ModelContact_ReductionTest`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ModelContact/ReductionTest.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_Padding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/Padding.lean), [`EffectiveVojta_Patch_PrincipalOpens`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Patch/PrincipalOpens.lean), [`EffectiveVojta_PolynomialEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/PolynomialEncoding.lean), [`Transcendence_Eff_External`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/External.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE428`, `OAIQ844VE429`, `OAIQ844VE430` and `OAIQ844VE431` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE439`, `OAIQ844VE440`, `OAIQ844VE441`, `OAIQ844VE442`, `OAIQ844VE443` and `OAIQ844VE444`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_b8.hex_7a.Def_OAIQ844VE428
import Definitions.hex_37.hex_17.Def_OAIQ844VE429
import Definitions.hex_42.hex_ec.Def_OAIQ844VE430
import Definitions.hex_54.hex_2a.Def_OAIQ844VE431

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

section
open Polynomial


theorem surjective_decodeCoeff : Surjective decodeCoeff := by
  intro p
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases h : p = 0
    · exact ⟨[], h.symm⟩
    obtain ⟨l, hl⟩ := ih p.divX (degree_divX_lt h)
    refine ⟨encodeRat (p.coeff 0) :: l, ?_⟩
    change C (decodeRat _) + X * decodeCoeff l = p
    rw [decodeRat_encodeRat, hl, add_comm, X_mul_divX_add]

end

/-! ## Multivariate polynomials -/

open MvPolynomial

section
variable {α : Type} {R : Type*} [CommSemiring R]
variable (dec : α → R) (n : ℕ)

theorem decodePoly_mul_X (l : PolyCode α) (i : Fin n) :
    decodePoly dec n (l.map fun t => (i.val :: t.1, t.2)) = decodePoly dec n l * X i := by
  unfold decodePoly
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt, Fin.eta]
    rw [ih, add_mul, mul_assoc, mul_comm (X i)]

theorem surjective_decodePoly (h : Surjective dec) :
    Surjective (decodePoly dec n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨z,rfl⟩ := h a
    exact ⟨_, decodePoly_const dec n z⟩
  | add _ _ ih jj =>
    obtain ⟨l,rfl⟩ := ih
    obtain ⟨r,rfl⟩ := jj
    exact ⟨_, decodePoly_append dec n l r⟩
  | mul_X _ i ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨_, decodePoly_mul_X dec n l i⟩

end


end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem val_surjective : Function.Surjective Coeff.val :=
  OAI.NumberTheory.Transcendence.Effective.surjective_decodeCoeff

variable {q : Coeff} {α : K}

namespace Represents

theorem eval_map [CharZero K] (h : q.Represents α) (f : K →+* F) :
    q.eval (f α) = 0 := by
  rw [← Coeff.map_eval, Coeff.eval_eq, h.1, minpoly.aeval, map_zero]

variable [NumberField K]

theorem eval_surjective (h : q.Represents α) :
    Function.Surjective (Coeff.eval · α) := by
  intro x
  have hx : x ∈ (Polynomial.aeval α : ℚ[X] →ₐ[ℚ] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_toSubalgebra, h.2]
    trivial
  obtain ⟨p, hp⟩ := hx
  obtain ⟨p', rfl⟩ := Coeff.val_surjective p
  exact ⟨p', (Coeff.eval_eq ..).trans hp⟩

theorem lift [CharZero F] (h : q.Represents α) (β : F) (hβ : q.eval β = 0) :
    ∃ f : K →+* F, f α = β := by
  have hα : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  let i : K →ₐ[ℚ] ℚ⟮α⟯ :=
    (AlgHom.id ℚ K).codRestrict ℚ⟮α⟯.toSubalgebra (by rw [h.2]; intro; trivial)
  rw [Coeff.eval_eq, h.1] at hβ
  let b : {x // x ∈ (minpoly ℚ α).aroots F} :=
    ⟨β, mem_aroots.mpr ⟨minpoly.ne_zero hα, hβ⟩⟩
  exact ⟨(((algHomAdjoinIntegralEquiv ℚ hα).symm b).comp i).toRingHom,
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hα b⟩

end Represents
end Coeff

namespace Poly

open MvPolynomial

theorem val_surjective [NumberField K] {q : Coeff} {α : K}
    (h : q.Represents α) (n : ℕ) :
    Function.Surjective (Poly.val · α n) :=
  OAI.NumberTheory.Transcendence.Effective.surjective_decodePoly _ _ h.eval_surjective

theorem eval_ofFn [Algebra K F] {n : ℕ} (p : Poly) (α : K) (x : Fin n → F) :
    p.eval (algebraMap K F α) (List.ofFn x) = MvPolynomial.aeval x (p.val α n) :=
  p.eval_ofFn' ..

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Patch_PrincipalOpens
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal opens on an affine patch

The nonvanishing loci of coded polynomials form a basis on the patch. Testing
all those that contain the generic point therefore detects genericity.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}}

variable {K : Type} [Field K] {π : X ⟶ Sp K} (P : Patch π)

lemma isUnit_eval (α : K) (p : Poly) {F : Type} [Field F] [Algebra K F]
    {x : X.pt F} (h : π.pt x = Sp.pt (algebraMap K F)) :
    IsUnit (P.eval (p.val α P.n) x.support) ↔
      p.eval (algebraMap K F α) (P.coord x) ≠ 0 := by
  rw [coord, p.eval_ofFn, ← P.eval_ev h, Scheme.pt.eval_def,
    ← isUnit_iff_ne_zero, isUnit_map_iff]

lemma mem_outside (α : K) (p : Poly) {F : Type} [Field F] [Algebra K F]
    {x : X.pt F} (h : π.pt x = Sp.pt (algebraMap K F)) :
    x.support ∈ P.outside α p ↔
    x.support ∈ P.U ∧ p.eval (algebraMap K F α) (P.coord x) ≠ 0 := by
  exact and_congr_right fun hx =>
    (P.chart.reg_eval _ _ hx).mem_unitOpen.trans (P.isUnit_eval α p h)

variable [NumberField K] {k : Coeff} {α : K}

lemma exists_outside_le (hα : k.Represents α)
    {x : X} (hx : x ∈ P.U) {V : X.Opens} (hv : x ∈ V) :
    ∃ p : Poly, x ∈ P.outside α p ∧ P.outside α p ≤ V := by
  obtain ⟨q, hu, h⟩ := P.chart.exists_eval_unitOpen hx V hv
  obtain ⟨p, rfl⟩ := Poly.val_surjective hα P.n q
  exact ⟨p, ⟨hx, hu⟩, h⟩

lemma eq_genericPoint [IrreducibleSpace X] (hα : k.Represents α)
    (hU : genericPoint X ∈ P.U) {x : X}
    (h : ∀ p, genericPoint X ∈ P.outside α p → x ∈ P.outside α p) :
    x = genericPoint X := by
  have h' : x ⤳ genericPoint X := specializes_iff_forall_open.mpr fun s hs hx => by
    obtain ⟨p, hp, hp'⟩ := P.exists_outside_le hα hU (V := ⟨s, hs⟩) hx
    exact hp' (h p hp)
  exact (h'.antisymm (genericPoint_specializes x)).eq

end OAI.NumberTheory.EffectiveVojta.Patch
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Properness
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properness of the exceptional set

The complement of the proposed exceptional set is nonempty exactly when the
corresponding polynomial system is solvable over an algebraically closed field.
The choice of that extension field does not affect the criterion.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
  {P : Patch π} {α : K} {k : Coeff} {q : EqPatch}
  (hα : k.Represents α) (hq : q.Encodes α P) (p : Poly)

include hα hq

lemma off_iff {F : Type} [Field F] [CharZero F] (β : F) (xs : List F) :
    Off k q p β xs ↔
    ∃ (_ : Algebra K F) (x : X.pt F), algebraMap K F α = β ∧
      π.pt x = Sp.pt (algebraMap K F) ∧ P.coord x = xs ∧ x.support ∈ P.outside α p := by
  constructor
  · rintro ⟨hβ, he, hp⟩
    obtain ⟨i, rfl⟩ := hα.lift β hβ
    let := i.toAlgebra
    obtain ⟨x, h, hx, rfl⟩ := (hq.2 xs).mp he
    exact ⟨inferInstance, x, rfl, h, rfl, (P.mem_outside _ _ h).mpr ⟨hx, hp⟩⟩
  · rintro ⟨i, x, rfl, h, rfl, hm⟩
    obtain ⟨hx, hp⟩ := (P.mem_outside _ _ h).mp hm
    exact ⟨hα.eval_map _, (hq.2 _).mpr ⟨x, h, hx, rfl⟩, hp⟩

variable [LocallyOfFiniteType π]

lemma exists_off_iff (F : Type) [Field F] [CharZero F] [IsAlgClosed F] :
    (∃ β : F, ∃ xs, Off k q p β xs) ↔ (P.outside α p : Set X).Nonempty := by
  constructor
  · rintro ⟨β, xs, ho⟩
    obtain ⟨_, x, -, -, -, hx⟩ := (off_iff hα hq p _ _).mp ho
    exact ⟨x.support, hx⟩
  · intro h
    let := (IsAlgClosed.lift : K →ₐ[ℚ] F).toRingHom.toAlgebra
    obtain ⟨x, hx⟩ := π.exists_geom_of_locallyClosed (Sp.pt (algebraMap K F))
      h (P.outside α p).isOpen.isLocallyClosed
    exact ⟨_, _, (off_iff hα hq p _ _).mpr ⟨inferInstance, x.1, rfl, x.2, rfl, hx⟩⟩

end OAI.NumberTheory.EffectiveVojta.CutSolver
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Existence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of an accepted equation and bound

On a nonempty patch, consider all equations with nonempty principal open and all
candidate bounds. A simultaneous rejection would give a point in every dense
principal open, with arbitrarily large slack. The promise excludes this generic
counterexample.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u} {L G : Type} [Primcodable L] [Primcodable G]
  [Nonempty L] [Nonempty G] [Named L] [Named G] [ValidCode C L] [ValidCode C G]
  {F : Fam C} [∀ c, Field (F c)] [∀ c, CharZero (F c)]

def ready (D : Ctx L G F) {W : ManySortedModel C → Prop} (hw : Event W) : D.Ready W where
  U M := W M ∧ D.Reliable M
  evt := hw.and D.reliable
  ready := by
    rintro ⟨⟨k, rows⟩, g⟩ promise
    obtain ⟨q, l, inRows, K, _, _, X, _, π, _, P, α, hα, hq, hne, safe⟩ := promise
    have hU : genericPoint X ∈ P.U := by
      obtain ⟨z, hz⟩ := hne
      exact (genericPoint_specializes z).mem_open P.U.isOpen hz
    obtain ⟨j, e⟩ := List.mem_iff_getElem?.mp inRows
    let ok (p : Poly) := genericPoint X ∈ P.outside α p
    have feasible {p} (hp : ok p) : Feasible k q p := by
      intro T _ _ _
      exact (exists_off_iff hα hq p T).mpr ⟨_, hp⟩
    let a (p : Poly) (n : ℕ) : Answer := ((j, p), n)
    refine ⟨{b | ∃ p n, ok p ∧ b = a p n}, ?_, ?_⟩
    · rintro M ⟨hW, _, _, inj, read⟩ reject
      -- Consequences of rejecting all candidates.
      have failures := fun (p) (hp : ok p) (n) =>
        (read k rows g j q l p n e (feasible hp)).mp (reject (a p n) ⟨p, n, hp, rfl⟩)
      -- Use one to identify the counterexample point.
      obtain ⟨p₀, hp₀, -⟩ := P.exists_outside_le hα hU hU
      obtain ⟨⟨xs, hx, ho⟩, -, bad⟩ := failures p₀ hp₀ 0
      obtain ⟨_, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p₀ _ _).mp ho
      refine safe M hW x hπ ?_ hout.1 hβ hx (fun n => (failures p₀ hp₀ n).2.1) bad
      -- Using all gives genericity of x.
      refine P.eq_genericPoint hα hU fun p hp => ?_
      obtain ⟨xs, hxs, ho⟩ := (failures p hp 0).1
      refine (P.mem_outside α p hπ).mpr ⟨hout.1, ?_⟩
      rw [hβ, inj (hx.trans hxs.symm)]
      exact ho.2.2
    · rintro _ ⟨p₁, n₁, hp₁, rfl⟩ _ ⟨p₂, n₂, hp₂, rfl⟩
      obtain ⟨p, hp, hsub⟩ := P.exists_outside_le hα hU
        (V := P.outside α p₁ ⊓ P.outside α p₂) ⟨hp₁, hp₂⟩
      refine ⟨a p (max n₁ n₂), ⟨_, _, hp, rfl⟩, ?_⟩
      rintro M ⟨-, _, _, -, read⟩ reject
      specialize read k rows g j q l
      obtain ⟨⟨xs, hx, ho⟩, hn, bad⟩ := (read _ _ e (feasible hp)).mp reject
      obtain ⟨alg, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p _ _).mp ho
      -- The same counterexample also fails each of the two weaker tests.
      have also (p' : Poly) (n' : ℕ) (hp' : ok p') (hout' : x.support ∈ P.outside α p')
          (hn' : n' ≤ max n₁ n₂) :
          M.test D.Reject ((k, rows), g) (a p' n') :=
        (read _ _ e (feasible hp')).mpr
          ⟨⟨_, hx, (off_iff hα hq p' _ _).mpr ⟨alg, x, hβ, hπ, rfl, hout'⟩⟩,
          le_trans (Nat.cast_le.mpr hn') hn, bad⟩
      exact ⟨also _ _ hp₁ (hsub hout).1 (le_max_left _ _),
        also _ _ hp₂ (hsub hout).2 (le_max_right _ _)⟩

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_8072_1_6866 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_6707 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6870 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_6706 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6881 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_6725 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6893 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_6669 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6896 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_6645 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6905 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_6601 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6907 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_6581 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6913 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_6633 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6916 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_6646 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6919 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6731 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6921 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6729 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6922 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6730 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6923 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6727 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6934 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6734 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6941 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6751 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6942 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6752 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6948 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6735 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_6978 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_6870 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6993 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_6913 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_6999 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_6905 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7004 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_6896 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7037 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_6804 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7049 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_6916 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7059 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_6893 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7075 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_6866 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7076 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_6907 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7091 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_6821 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_7099 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_6881 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7111 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6922 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7112 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6919 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7113 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6923 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7114 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_6921 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7121 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6941 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7128 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6942 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7130 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6934 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7131 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_6948 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7158 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_7037 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7180 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_7091 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_7181 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_7075 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7187 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_7004 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7217 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_7076 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7218 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_7049 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7224 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_6999 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7229 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_6978 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7242 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_7059 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7245 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_6993 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7292 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_7099 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7301 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7114 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7302 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7111 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7303 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7113 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7304 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7112 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7316 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7131 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7322 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7130 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7324 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7128 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7329 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7121 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7359 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_7218 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7378 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_7181 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7396 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_7158 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7400 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_7180 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_7403 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_7217 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7417 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_7224 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7436 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_7242 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7458 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_7292 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7487 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_7229 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7488 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_7245 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7490 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_7187 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7491 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7303 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7492 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7301 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7493 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7302 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7494 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7304 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7502 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7316 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7506 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7329 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7507 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7324 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7509 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7322 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7537 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_7378 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7551 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_7417 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7565 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_7458 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7586 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_7400 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_7594 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_7488 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7597 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_7359 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7631 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_7490 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7644 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_7436 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7645 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_7403 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7648 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_7487 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7655 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_7396 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_7675 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7492 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7676 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7493 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7677 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7494 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7678 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_7491 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7685 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7506 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7696 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7507 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7698 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7509 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_7701 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_7502 H B K θ

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_2

omit g in
@[reducible] noncomputable def ec27162_10641_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) ec27162_10641_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) ec27162_10641_1_24

omit g in
@[reducible] noncomputable def ec27162_10641_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_24

omit g in
@[reducible] noncomputable def ec27162_10641_1_95 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) ec27162_10641_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_60

omit g in
@[reducible] noncomputable def ec27162_10641_1_126 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131071000104857500))

omit g in
@[reducible] noncomputable def ec27162_10641_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131071000098303900))

omit g in
@[reducible] noncomputable def ec27162_10641_1_131 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec27162_10641_1_12 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec27162_10641_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_98

omit g in
@[reducible] noncomputable def ec27162_10641_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec27162_10641_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit g in
@[reducible] noncomputable def ec27162_10641_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec27162_10641_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit g in
@[reducible] noncomputable def ec27162_10641_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32767000055705500))

omit g in
@[reducible] noncomputable def ec27162_10641_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328000))

omit g in
@[reducible] noncomputable def ec27162_10641_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800000002640))

omit g in
@[reducible] noncomputable def ec27162_10641_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80000000012))

omit g in
@[reducible] noncomputable def ec27162_10641_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910326400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910326400) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910326400))

omit g in
@[reducible] noncomputable def ec27162_10641_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec27162_10641_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_155

omit g in
@[reducible] noncomputable def ec27162_10641_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec27162_10641_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit g in
@[reducible] noncomputable def ec27162_10641_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec27162_10641_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec27162_10641_1_25 ec27162_10641_1_39 ec27162_10641_1_165

omit g in
@[reducible] noncomputable def ec27162_10641_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec27162_10641_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec27162_10641_1_28 ec27162_10641_1_46 ec27162_10641_1_156

omit g in
@[reducible] noncomputable def ec27162_10641_1_330 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_6) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_6 ec27162_10641_1_81 (ec27162_10641_1_126 B)

omit g in
@[reducible] noncomputable def ec27162_10641_1_340 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_35) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_35 ec27162_10641_1_81 (ec27162_10641_1_127 B)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeDiscrepancy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pairing the elimination identity with short rows

For any finite set of labels, arbitrarily large primes admit an identity
relating a base polynomial of low degree to invariant derivatives of the seed.
Pairing its coefficients with a short row ensures nonvanishing at the target.
On jets at the chosen labels this pairing multiplies the base polynomial by
a row-dependent factor modulo `θ^L * d`. The derivative terms supply the
remaining discrepancy.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Preparation OAI.NumberTheory.ABC.Witt MvPolynomial Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {A D κ H c B K : ℝ}

section
variable (S : SeedData A D κ H c)
variable {p : ℕ}

local notation "Q" => lastWeight p S.s
local notation "X'" => basePower p S.s (ι := Vars' S)
local notation "baseArgs" => X' ∘ seed S ∘ S.project

/-! ## Pairing -/

variable [Fact p.Prime]

-- Hence the pairing with a short row accesses the base polynomial having those
-- coefficients, up to the auxiliary factors and a multiple of the prescribed factor.
lemma jet_pair {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z)
    (a : M S → ZMod p) (i : M S) :
    Jet (center p S.s z) (Q / 2) (pair S a (v S i))
      (X' none ^ L * X' (seed S S.d) * pair S a (w S i) +
        X' (u S i) * X' (seed S S.b) * aeval baseArgs (fromCoeffs a)) := by
  unfold pair
  rw [aeval_fromCoeffs, algebraMap_eq, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Jet.sum fun j _ => ((jet_entry S hz i j).mul_left _).trans (Jet.of_eq ?_)
  rw [mul_add, add_comm]
  congr 1
  · exact mul_left_comm ..
  · rw [← mul_assoc (X' _)]
    exact mul_left_comm ..

/-! ## Bringing in the seed jet properties -/

variable (h : Setup A D κ H c B K) (t : Target S B K)
variable (F : Finset (Vars' S → ℤ)) (f : WP S.τ S.s (ZMod p))
    (hf : SeedPolynomial A S.project (sizes H S.z₀) S.b S.d
      (F.image fun z => z ∘ seed S) f)
include h hf

/-! ## Constructing the discrepancy -/

open scoped Classical in
lemma discrepancy (hp : cut A < p)
    (det : ((mat S t.z).det : ZMod p) ≠ 0)
    (hF : ∀ z ∈ F, label S t.L z) :
    HasDiscrepancy p S.s B t.T H (.inl S.d) t.L t.z F := by
  -- Elimination
  obtain ⟨g, ng, dg, I, r, bounds, eqn⟩ := Elimination.identity A
    (le_trans (by norm_num) h.hA) S.τ S.cardτ S.s S.hs' p hp f hf.1
    (by rw [← lastWeight_cast]; exact hf.2.1)
  change aeval (basePower p S.s) g = _ at eqn
  rw [← lastWeight_cast] at bounds
  let a : M S → ZMod p := coeffVec _ g
  have ag : fromCoeffs a = g := fromCoeffs_coeffVec (Nat.le_floor dg)
  have na : a ≠ 0 := fun ha => ng (by rw [← ag, ha, map_zero])
  -- Pairing
  obtain ⟨i, hi⟩ := choose_row S t det a na
  let m (α : I) := X' (u S i) * inc S (r α)
  choose Y Z dY dZ low jet using fun α : I =>
    import_jet S h t F f hf α (bounds α α.property).1
  refine ⟨I, inferInstance, pair S a (v S i), pair S a (w S i), m, Y, Z,
    deg_pair S a _ h.oneB, deg_pair S a _ h.oneB, ?_, dY, dZ, short_pair S t a i,
    low, hi, ?_⟩
  · intro α
    have hr : Deg (wt p) (cut A * Q) (inc S (r α)) :=
      (bounds α α.property).2.rename fun _ => le_rfl
    refine ((deg_basePower _ _ _).mul hr).mono ?_
    rw [add_comm, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right h.cutB (Nat.cast_nonneg _)
  · intro z hz
    refine ⟨(jet_pair S (hF z hz) a i).trans ((Jet.refl _).add ?_),
      fun α => (jet α z hz).2⟩
    -- Use the elimination identity, then replace derivatives on jets.
    rw [ag, ← inc_aeval, eqn, ← Finset.sum_attach, map_sum, Finset.mul_sum]
    refine Jet.sum fun α _ => ?_
    rw [map_mul, mul_mul_mul_comm]
    exact (jet α z hz).1.mul_left _

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1468 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1370 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1828 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1766 p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContact_ReductionTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting contact in a model

Reduction exists and is unique at each nonexcluded finite place. Lifting
in a patch disjoint from the closed target proves finiteness of the
contacts. When the guards pass, `Presented.test_iff` characterizes
contact by evaluating coordinates and polynomials at the original point.
This argument works for arbitrary valuations.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.ModelContact

open ContactCode

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] {R : ValuationSubring F}

variable {m : ModelContact π D} {α : k} {p : Patch π} {C : ContactCode}

theorem eqns_iff {q : Patch m.model} {piece : Recipe × List Poly}
    (h : m.ChartAt α p q piece) (x : X.pt F)
    (y : m.Y.pt R) (hy : y.map R.subtype = m.j.pt x) (hq : y.support ∈ q.U) :
    (∀ b ∈ piece.2, Check false ((π.pt x).toRingHom α) (· ∈ R)
      (q.coord (m.j.pt x)) b) ↔ y.support ∈ m.target := by
  obtain ⟨B, hB, he⟩ := h.2
  let Bad (b : MvPolynomial (Fin q.n) k) :=
    Maximal (· ∈ R) (b.eval₂ (π.pt x).toRingHom (q.ev (m.j.pt x)))
  have HC (b : Poly) : Check false ((π.pt x).toRingHom α) (· ∈ R) (q.coord (m.j.pt x)) b ↔
      Bad (b.val α q.n) := by
    simp [Check, Patch.coord, Poly.eval_ofFn', Bad]
  simp_rw [HC]
  change (∀ b ∈ piece.2, Bad ((fun b : Poly => b.val α q.n) b)) ↔ _
  rw [← List.forall_mem_map, he, List.forall_mem_map, hB _ hq]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  have hb : (m.model.pt (m.j.pt x)).toRingHom =
      (π.pt x).toRingHom.comp (countingBase m.S).val.toRingHom :=
    RingHom.ext (m.base_j x)
  unfold Bad
  rw [MvPolynomial.eval₂_map, ← hb, ← q.chart.eval_ev, ← hy,
    y.eval_map_of_reg _ _ (q.chart.reg_eval _ _ hq)]
  rw [show (R.subtype (y.eval (q.eval b)) : F) = ↑(y.eval (q.eval b)) from rfl,
    maximal_val, Scheme.pt.eval_def, isUnit_map_iff]

/-- Detection on a reduction by the model test. -/
theorem Presented.test_iff (h : m.Presented α p C)
    (x : X.pt F) (hx : x.support ∈ p.U)
    (y : m.Y.pt R) (hy : y.map R.subtype = m.j.pt x) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (· ∈ R) ↔
      C.Pass ((π.pt x).toRingHom α) (· ∈ R) ∧ y.support ∈ m.target := by
  rw [Test, h.flag]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t, ht, ys, hys, zs, hz, hi, hb⟩
    change zs = ys at hz
    subst zs
    obtain ⟨q, hq⟩ := h.chart t ht
    obtain ⟨hq', rfl⟩ := (hq.1 x hx ys).mp hys
    exact (eqns_iff hq x y hy ((patch_iff q y hy).mpr ⟨hq', hi⟩)).mp hb
  · intro hm
    obtain ⟨t, ht, q, hq, hyq⟩ := h.cover y.support
    obtain ⟨hq', hi⟩ := (patch_iff q y hy).mp hyq
    exact ⟨t, ht, _, (hq.1 x hx _).mpr ⟨hq', rfl⟩, _,
      show _ = _ from rfl, hi, (eqns_iff hq x y hy hyq).mpr hm⟩

theorem Presented.testCorrect (h : m.Presented α p C) :
    TestCorrect π D m.hit α p C where
  std x hx w ht := by
    have hw := ht.1.std h.omits
    obtain ⟨y, hy, -⟩ := m.reduction x w hw
    refine ⟨hw, y, hy, ((h.test_iff x hx y hy).mp ?_).2⟩
    simpa only [mem_finRing]
  val x hx R y hy hD := by
    refine (h.test_iff x hx (m.j.pt y) ?_).mpr ⟨pass_val (base_mem π y hy), ?_⟩
    · rw [← hy, Scheme.pt.pt_map]
    · rw [Scheme.pt.support_pt]
      change y.support ∈ m.j ⁻¹' m.target
      rwa [m.preimage]

end OAI.NumberTheory.EffectiveVojta.ModelContact
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

theorem ec69537_1574_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec69537_1574_1_95 P) (ec69537_1574_1_93 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec69537_1574_1_95 P) (ec69537_1574_1_93 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 19924768308) ec69537_1574_1_90 (ec69537_1574_1_219 P) (Nat.add ec69537_1574_1_236 ec69537_1574_1_238) (ec69537_1574_1_390 P (ec69537_1574_1_388 P (ec69537_1574_1_378 P (ec69537_1574_1_305 P (ec69537_1574_1_235 P ec69537_1574_1_176 ec69537_1574_1_194 Bool.true Bool.false (ec69537_1574_1_321 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec69537_1574_1_93 P) (ec69537_1574_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec69537_1574_1_95 P) (ec69537_1574_1_93 P) h) (ec69537_1574_1_179 P))) (ec69537_1574_1_348 P)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec69537_1574_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec69537_1574_1_95 P) (ec69537_1574_1_93 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec69537_1574_1_95 P) (ec69537_1574_1_93 P)) (ec69537_1574_1_391 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec27420_2864_1_90

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


