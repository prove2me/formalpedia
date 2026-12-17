-- Prove2me | Definitions.hex_db.hex_80.Def_OAIQ844VE425
-- name    : OAIQ844VE425
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:03:53.122686+00:00
-- url     : https://prove2.me/theorems/db80c9a9-2311-5d3e-bab2-1c2a66aaf426
-- title:
--   Definitions bundle OAIQ844VE425 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 253 declarations of OpenAI's Lean: 245 definitions and 8 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1326`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1329`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1332`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1334`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1337`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1352`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1354`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1355`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1357`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1358`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1360`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1362`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1363`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1364`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1365`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1366`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1367`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1369`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1373`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1374`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1376`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1378`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1380` and 205 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE416` and `OAIQ844VE417` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE430` and `OAIQ844VE431`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_ad.hex_22.Def_OAIQ844VE416
import Definitions.hex_eb.hex_0b.Def_OAIQ844VE417

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec73929_6895_1_316 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))))))) → ∀ {M Y Z : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) M → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.wt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Z → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@OAI.NumberTheory.ABC.Witt.scaledWt.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size B K H a (@Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) B)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)))) Y → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) fun (c : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) fun (d : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)
    (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.T B K H a) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) K) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) c) (And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real
    (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) K) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) d) (And (@Eq.{1} (ZMod p) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) ↦ ZMod p) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0}
    (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@Algebra.id.{0} (ZMod p)
    (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)))) (@OAI.NumberTheory.ABC.Witt.waeval.{0, 0, 0} p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod p) (ZMod.commRing p) (ZMod.commRing p) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) ec_h0 x₀)) c) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) (∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int), @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x))
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) Y (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.basePower (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.nz B K H a) (@Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a))) Z) → @OAI.NumberTheory.ABC.Witt.Jet.{0, 0} p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ZMod p) (ZMod.commRing p) ec_h0 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.center
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) ec_h0 x) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)
    (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@instHSub.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@SubNegMonoid.toSub.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AddGroup.toSubNegMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AddMonoidAlgebra.ring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))))))) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p)
    (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)
    (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))
    (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p)
    (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)
    (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) M Y)) c) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHMul.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) (@DFunLike.coe.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0}
    (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)
    (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0}
    (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) ↦ @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@AlgHom.funLike.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)
    (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0}
    (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0}
    (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull B K H a p ec_h0) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@instHMul.{0}
    (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.instMul.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAdd.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) (@HPow.hPow.{0, 0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) Nat (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@instHPow.{0, 0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) Nat (@NPow.toPow.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Monoid.toNPow.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Semiring.toMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0}
    (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)))))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.basePower (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.nz B K H a) (@Option.none.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.L B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.basePower (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.nz B K H a) (@Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.d B K H a))))) d)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (ne : @Ne.{1} (ZMod p) (@Int.cast.{0} (ZMod p) (@AddGroupWithOne.toIntCast.{0} (ZMod p) (@Ring.toAddGroupWithOne.{0} (ZMod p) (@DivisionRing.toRing.{0} (ZMod p) (@Field.toDivisionRing.{0} (ZMod p) (@ZMod.instField p ec_h0))))) (x₀ (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))))) (@OfNat.ofNat.{0} (ZMod p) (nat_lit 0) (@Zero.toOfNat0.{0} (ZMod p) (@MulZeroClass.toZero.{0} (ZMod p) (@instMulZeroClassOfSemiring.{0} (ZMod p) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))))))))) ↦ @ec73929_6895_1_60 B K H a p ec_h0 g x₀ ne

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1321 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1223 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1322 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1215 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1323 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1219 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1324 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1212 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1325 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1217 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1326 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1210 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1327 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1227 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1328 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1228 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1329 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1224 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1330 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1225 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1331 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1226 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1332 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1229 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1333 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1230 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1334 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1232 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1335 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1231 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1336 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1234 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1337 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1233 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1338 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1235 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1351 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1249 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1352 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1257 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1353 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1252 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1354 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1251 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1355 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1256 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1357 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1250 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1358 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1248 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1360 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1273 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1362 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1274 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1363 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1261 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1364 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1269 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1365 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1264 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1366 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1265 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1367 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1258 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1368 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1272 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1369 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1266 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1371 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1268 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1373 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1260 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1374 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1262 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1376 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1271 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1377 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1311 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1378 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1306 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1380 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1290 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1381 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1278 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1382 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1293 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1383 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1307 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1384 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1287 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1385 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1300 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1386 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1277 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1387 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1295 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1388 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1301 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1389 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1282 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1390 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1297 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1392 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1310 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1393 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1284 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1395 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1299 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1396 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1283 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1397 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1312 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1398 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1298 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1399 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1304 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1400 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1294 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1401 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1292 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1403 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1286 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1404 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1296 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1405 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1291 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1406 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1305 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1407 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1276 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1408 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1309 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1409 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1303 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1410 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1275 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1411 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1280 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1412 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1308 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1413 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1281 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1414 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1279 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1415 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1326 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1416 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1314 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1417 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1324 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1418 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1325 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1419 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1323 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1420 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1319 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1421 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1313 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1422 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1320 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1423 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1322 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1424 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1318 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1425 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1316 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1426 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1321 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1427 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1317 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1428 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1315 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1429 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1330 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1430 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1329 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1431 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1327 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1432 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1331 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1433 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1328 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1434 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1332 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1435 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1334 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1436 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1333 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1437 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1335 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1438 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1336 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1439 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1337 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1440 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1338 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1453 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1357 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1455 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1355 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1457 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1353 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1458 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1358 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1459 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1352 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1460 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1351 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1462 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1366 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1463 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1373 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1464 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1364 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1466 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1362 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1467 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1374 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1470 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1371 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1471 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1369 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1472 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1368 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1473 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1376 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1474 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1363 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1475 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1365 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1476 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1360 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1478 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1403 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1480 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1409 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1481 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1383 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1482 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1381 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1483 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1405 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1484 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1393 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1485 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1412 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1486 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1395 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1488 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1388 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1489 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1401 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1490 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1382 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1491 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1407 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1492 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1413 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1493 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1399 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1494 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1397 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1495 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1396 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1496 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1377 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1497 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1390 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1498 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1410 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1499 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1398 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1501 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1411 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1502 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1392 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1503 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1378 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1504 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1387 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1505 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1406 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1506 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1414 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1507 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1404 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1508 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1385 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1509 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1380 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1510 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1384 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1511 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1386 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1512 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1408 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1513 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1389 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1514 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1400 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1515 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1415 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1516 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1423 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1517 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1424 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1518 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1427 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1519 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1417 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1520 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1421 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1521 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1422 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1522 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1428 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1523 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1418 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1524 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1416 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1525 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1426 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1526 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1419 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1527 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1420 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1528 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1425 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1529 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1430 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1530 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1429 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1531 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1431 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1532 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1433 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1533 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1432 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1534 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1434 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1535 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1436 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1536 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1437 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1537 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1435 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1538 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1440 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1539 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1438 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1540 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1439 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1553 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1459 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1554 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1460 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1555 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1453 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1558 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1458 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1559 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec73929_6895_1_1455 B K H a

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1561 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_55 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1467 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1562 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1476 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1563 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1466 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1565 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) (ec73929_6895_1_35 p) (ec73929_6895_1_143 B K H a p) (ec73929_6895_1_55 p) (ec73929_6895_1_166 B K H a p) (ec73929_6895_1_54 p)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1464 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1566 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1463 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1567 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1462 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1568 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1474 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1570 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1470 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1571 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1471 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1572 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1473 B K H a p

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1573 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1472 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1574 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_1475 B K H a p

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1576 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_155 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1496 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1577 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1484 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1578 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Add.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1508 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1579 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1478 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1580 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1498 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1581 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1505 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1582 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1497 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1583 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1488 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1584 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1512 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1585 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Module.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) (ec73929_6895_1_71 p ec_h0) (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1504 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1587 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1483 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1590 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) → AddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1509 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1591 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Nat → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1501 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1592 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1506 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1593 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1481 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1594 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @DistribMulAction.{0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toMonoid.{0} (ZMod p) (ec73929_6895_1_71 p ec_h0)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_151 B K H a p ec_h0))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1482 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1595 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → OAI.NumberTheory.ABC.Witt.W.{0} p (ec73929_6895_1_39 B K H a) (ZMod p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1510 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1596 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1503 B K H a p ec_h0

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1597 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} (h : @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x), p_1 (@Classical.choose.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) p_1 h) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1494 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1598 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Mul.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1486 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1599 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1511 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1600 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1507 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1601 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1480 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1602 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1491 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1603 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (ec73929_6895_1_59 p ec_h0) (ec73929_6895_1_155 B K H a p ec_h0) (ec73929_6895_1_151 B K H a p ec_h0) (ec73929_6895_1_181 B K H a p ec_h0) (ec73929_6895_1_178 B K H a p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1495 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1604 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → Prop} → (@Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) fun (x : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0)) ↦ p_1 x) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_6895_1_1513 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1605 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1485 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1606 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1493 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1607 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1502 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1608 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0))) (@CommSemiring.toSemiring.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Algebra.id.{0} (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p ec_h0)))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a))) Nat Nat.instAddMonoid)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1490 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1609 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0) (ec73929_6895_1_135 B K H a)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1492 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1611 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1499 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1612 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → NonUnitalNonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat ec73929_6895_1_18) (ec73929_6895_1_71 p ec_h0)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1514 B K H a p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1613 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1524 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1614 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1519 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1615 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1515 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1616 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1522 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1617 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1523 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1618 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1526 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1619 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1520 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1620 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1518 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1621 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1521 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1622 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) ↦ ec73929_6895_1_1516 B K H a p ec_h0 W'

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1623 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1525 B K H a p ec_h0 V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1624 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) Nat Nat.instAddMonoid)) (ec73929_6895_1_54 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec73929_6895_1_1517 B K H a p ec_h0 x₀

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1625 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1531 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1626 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → Fact (Nat.Prime p) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1530 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1627 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1533 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1628 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) ↦ ec73929_6895_1_1529 B K H a p ec_h0 I fin

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1629 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0) → ZMod p → ZMod p :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (x₀ : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (V : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_342 B K H a) (ZMod p) (ec73929_6895_1_330 p ec_h0)) ↦ ec73929_6895_1_1532 B K H a p ec_h0 x₀ V

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1630 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1534 B K H a p ec_h0 I M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1631 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1536 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1632 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1537 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1633 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_247 B K H a) (ZMod p) (ec73929_6895_1_235 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1535 B K H a p ec_h0 I fin M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1634 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_59 p ec_h0) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1539 B K H a p ec_h0 I fin W' M Y

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1635 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (p : Nat) → (ec_h0 : Fact (Nat.Prime p)) → (I : Type) → Fintype.{0} I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) → (I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) (I : Type) (fin : Fintype.{0} I) (W' : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_437 B K H a) (ZMod p) (ec73929_6895_1_425 p ec_h0)) (M : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_529 B K H a) (ZMod p) (ec73929_6895_1_517 p ec_h0)) (Y : I → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec73929_6895_1_637 B K H a) (ZMod p) (ec73929_6895_1_620 p ec_h0)) ↦ ec73929_6895_1_1538 B K H a p ec_h0 I fin W' M Y

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27162_8072_1_5996 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), Not (@LT.lt.{0} Real Real.instLT (ec27162_8072_1_5867 A D κ H c B S) (ec27162_8072_1_5776 H T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_5966 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (h : Not (@LT.lt.{0} Real Real.instLT (ec27162_8072_1_5867 A D κ H c B S) (ec27162_8072_1_5776 H T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_8072_1_5966 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_8072_1_5966 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_8072_1_5967 A D κ H c B S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_8072_1_5966 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_5923 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_8072_1_5967 A D κ H c B S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_8072_1_5969 A D κ H c B S).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_5923 H B) (ec27162_8072_1_1549 H B).1)) (ec27162_8072_1_5995 A D κ H c B S T h))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48883067041668) ec85815_3236_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1337128461708882217980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1337128461708882217980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1337128461708882217980) (nat_lit 1) ec85815_3236_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1337128461708882217980))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


