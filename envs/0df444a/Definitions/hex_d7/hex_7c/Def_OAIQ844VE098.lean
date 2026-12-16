-- Prove2me | Definitions.hex_d7.hex_7c.Def_OAIQ844VE098
-- name    : OAIQ844VE098
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:25:33.845538+00:00
-- url     : https://prove2.me/theorems/d77c8cd7-0dda-539c-85d4-eb7587ec9363
-- title:
--   Definitions bundle OAIQ844VE098 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 761 declarations of OpenAI's Lean: 688 definitions, 3 inductive types or structures and 70 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.Inputs.Certified`, `OAI.NumberTheory.EffectiveVojta.Obstruction.Inputs.GivesProbes`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.EventuallyUndecodable`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Helper`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.DN`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Decodable`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Index`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.MLeg`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.MinusN`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.PlusN`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.SizeEstimates`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2031_1_189` and 651 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_AsymptoticEstimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AsymptoticEstimates.lean), [`EffectiveVojta_Obstruction_CertifiedProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean), [`EffectiveVojta_Obstruction_HelperAndTargetStacks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HelperAndTargetStacks.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportCosts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportCosts.lean), [`Vojta_Geometry_Jacobian_PowerSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/PowerSplitting.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE053`, `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE061`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE110`, `OAIQ844VE120`, `OAIQ844VE121`, `OAIQ844VE122` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_46.hex_2c.Def_OAIQ844VE053
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_f6.hex_60.Def_OAIQ844VE061
import Definitions.hex_9e.hex_db.Def_OAIQ844VE069
import Definitions.hex_82.hex_72.Def_OAIQ844VE070
import Definitions.hex_92.hex_07.Def_OAIQ844VE071
import Definitions.hex_13.hex_84.Def_OAIQ844VE072

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27162_7006_1_91 :
    ∀ (H : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv H) :=
  fun (H : Real) ↦ (ec27162_7006_1_60 H).2.1

omit g in
theorem ec27162_7006_1_383 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B K : Real) ↦ (ec27162_7006_1_99 B K).2.2.2.2.2.2.2.2.2.2.1

omit g in
theorem ec27162_7006_1_590 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE K H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.KH B K H (ec27162_7006_1_314 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_676 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_91 H (ec27162_7006_1_555 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_1016 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false K H (ec27162_7006_1_590 A D κ H c B K g) (ec27162_7006_1_766 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_1020 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K H (ec27162_7006_1_766 A D κ H c B K g) (ec27162_7006_1_590 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_1117 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_47 K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_393 (ec27162_7006_1_47 K) ec27162_7006_1_513 (ec27162_7006_1_273 K (ec27162_7006_1_532 A D κ H c B K g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit g in
theorem ec27162_7006_1_1373 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_723 H K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27162_7006_1_723 H K) (ec27162_7006_1_1092 B K)) :=
  fun (H B K : Real) ↦ (ec27162_7006_1_1363 H B K).1

omit g in
theorem ec27162_7006_1_1413 :
    ∀ (H B K : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)))))))))) :=
  fun (H B K : Real) ↦ (ec27162_7006_1_1387 H B K).2.2.2.2

omit g in
theorem ec27162_7006_1_1424 :
    ∀ (H B K : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1129 B K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_753 H K) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_753 H K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1129 B K) (ec27162_7006_1_753 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1129 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_753 H K))))))))) :=
  fun (H B K : Real) ↦ (ec27162_7006_1_1413 H B K).2

omit g in
theorem ec27162_7006_1_1964 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ ec27162_7006_1_1726 H B K (ec27162_7006_1_1373 H B K (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_512 H K) (ec27162_7006_1_723 H K) (ec27162_7006_1_520 H K) (ec27162_7006_1_673 H K))) (ec27162_7006_1_1826 H B K)

omit g in
theorem ec27162_7006_1_1967 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ ec27162_7006_1_1726 H B K (ec27162_7006_1_1373 H B K (ec27162_7006_1_1377 H K)) (ec27162_7006_1_1826 H B K)

omit g in
theorem ec27162_7006_1_1994 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1967 H B K)

omit g in
theorem ec27162_7006_1_2869 :
    ∀ (H B K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ ec27162_7006_1_1964 H B K

omit g in
theorem ec27162_7006_1_2891 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_676 A D κ H c B K g

omit g in
theorem ec27162_7006_1_2977 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ ec27162_7006_1_1994 H B K

omit g in
theorem ec27162_7006_1_3045 :
    ∀ (H B K : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1437 H B K) :=
  fun (H B K : Real) ↦ ec27162_7006_1_2977 H B K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CertifiedProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The obstruction for one target

This variant of the arithmetic obstruction in the manuscript uses the cost bounds
for the abc inequality. It uses `⌈exp (1000 X)⌉` labels with one helper per
simulation prime. At a fixed height `H`, probes of polynomially bounded size
must exist for arbitrarily large `T`. This avoids tracking a cutoff on `T`
in the interval `[H, 2 H]`.

The argument uses two probes at every label. At helpers, it compares their
differences. At the target, it bounds the first probe at infinity and the second
at all finite primes. No disjointness or rank condition is required. Certificates
include agreement of jets at the target, with no restriction on the certificate
primes modulo four.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter
open Real (exp log)

/-- The probes admit a polynomial certificate for the distinguished target. -/
def Inputs.Certified {P : ProbeParameters} (w : Inputs P) {T : ℕ} (d : Probes P T)
    (p : ℕ) [Fact p.Prime] : Prop :=
  OAI.NumberTheory.ABC.HasCert
    (fun i x => (w.z i x : OAI.NumberTheory.ABC.Witt.W p P.s (ZMod p)))
    (fun i a => (d.probe i a).map Int.cast)
    false P.star
    (P.σ.Cstar * T * (p : ℝ) ^ (P.s - 1))
    (P.σ.rho * T * (p : ℝ) ^ (P.s - 1))

/-- Probes exist for arbitrarily large `T` with polynomial size control,
and certificates for arbitrarily large primes `p`. -/
def Inputs.GivesProbes {P : ProbeParameters} (w : Inputs P) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : Probes P T,
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ _ : Fact p.Prime, w.Certified d p

/-- One-target obstruction. -/
def ProbeObstruction : Prop :=
  ∀ (P : ProbeParameters) (w : Inputs P), ¬ w.GivesProbes

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The transport-price interface

A `Stage` records characteristic zero probes and transport data at one degree
parameter `T`. At arbitrarily large certificate primes `p`, we also want a
`Residue`: the decoder at the target, the split leakage bounds and ambient/packet
space coordinates. The price argument will show that with polynomial size control
this is impossible at arbitrarily large `T`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Transport Filter
open Real (log exp)
open Fintype (card)

/-- Probes with transport data. -/
structure Stage (P : ProbeParameters) (T : ℕ) extends Probes P T where
  /-- Transport coordinates. -/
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
  even_minus : EvenFibers minus
  even_plus : EvenFibers plus
  size_minus : log (card Minus) ≤ P.σ.B
  size_plus : log (card Plus) ≤ P.σ.cmask * P.σ.B
  /-- Transport matrices. -/
  R : Fin P.σ.N → Fin P.σ.n → Matrix D D ℤ
  det_ne (j) : (R P.star j).det ≠ 0
  small_R (j y x) : |(R P.star j y x : ℝ)| ≤ exp (P.σ.zeta * (T * P.H) / 4 / P.σ.n)
  tiny_R (i) (hi : i ≠ P.star) (j y x) :
    |(R i j y x : ℝ)| ≤ exp (exp (-160 * P.X) * (T * P.H) / P.σ.n)
  sim_R (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (R i j) =
      red (P.prime i ^ P.prec T) (R P.star j)

namespace Stage

attribute [instance] finD decD inhD finMinus decMinus inhMinus finPlus decPlus inhPlus

variable {P : ProbeParameters} {T : ℕ}

/-- Residue evidence for a stage at a single prime. -/
structure Residue (d : Stage P T) (p : ℕ) [Fact p.Prime] where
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
  aspect : log (card V) ≤ P.σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin P.σ.N → Fin P.σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B (fun i j =>
    discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus) (red p (d.R i j)))
  decode : CanDecode P.σ.beta (fun i a => red p (d.probe i a)) P.star π Fplus

attribute [instance] Residue.finV Residue.finB Residue.decV Residue.decB Residue.inhV Residue.inhB

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable (d : Stage P T) : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

end Stage

/-- No polynomial-size family of decodable stages. -/
def EventuallyUndecodable : Prop :=
  ∀ (P : ProbeParameters) (u v : ℕ), ∀ᶠ T : ℕ in atTop, ∀ d : Stage P T,
    card d.Row ≤ T ^ u → card d.Col ≤ T ^ u → card d.D ≤ T ^ v →
      ¬ d.Decodable

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HelperAndTargetStacks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The helper and target stacks

Same layout as in the earlier many-target obstruction. We use:
* `U`, containing the difference at each helper (target block zero);
* `B`, with just the target difference;
* `C`, with just the target first probe.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

abbrev MinusN := Fin P.σ.n → d.Minus
abbrev PlusN := Fin P.σ.n → d.Plus
abbrev DN := Fin P.σ.n → d.D

/-- Leg at M: block tag (label; the Unit factor for compatibility
with `Restore.IsStack`), transport row, probe column. -/
abbrev MLeg := Fin P.σ.N × Unit × d.DN × d.Col

/-- Index shape: input mask, transport column, M-leg, output mask, probe row. -/
abbrev Index := StackBound.Shape d.MinusN d.DN d.MLeg d.PlusN d.Row

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

section

/-- Helpers: indices other than the target. -/
abbrev Helper (P : ProbeParameters) := {i : Fin P.σ.N // i ≠ P.star}

/-- Simulation modulus attached to a helper. -/
def modulus (P : ProbeParameters) (T : ℕ) (i : Helper P) : ℤ :=
  (P.prime i : ℤ) ^ P.prec T

/-- Helper probe log-size budget. -/
def helperHeight (P : ProbeParameters) (T : ℕ) : ℝ := exp (-160 * P.X) * (T * P.H)

/-- Late-stage estimates needed for transfer. -/
structure Stage.SizeEstimates {P : ProbeParameters} {T : ℕ} (d : Stage P T) : Prop where
  height : 2 ≤ T * P.H
  floor : 1 ≤ helperHeight P T
  supply : 5 * (T * P.H) ≤ log |(↑(∏ i, modulus P T i) : ℝ)|
  size : ∀ m : ℕ, 1 ≤ m → m ≤ P.σ.mstar →
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.Index))) ≤ P.σ.zeta * (T * P.H)

end

variable (P : ProbeParameters)

lemma H_pos : 0 < P.H := (Real.exp_pos _).trans_le P.H_lo

@[reducible] noncomputable def ec4604_2031_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2031_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2031_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2031_1_30 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_3 P)

@[reducible] noncomputable def ec4604_2031_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_0 (ec4604_2031_1_4 P)

@[reducible] noncomputable def ec4604_2031_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_7 (ec4604_2031_1_3 P)

@[reducible] noncomputable def ec4604_2031_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_0 (ec4604_2031_1_8 P)

@[reducible] noncomputable def ec4604_2031_1_65 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_40 P)

@[reducible] noncomputable def ec4604_2031_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_46 P)

@[reducible] noncomputable def ec4604_2031_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_48 P)

@[reducible] noncomputable def ec4604_2031_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_2031_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 (ec4604_2031_1_48 P)

@[reducible] noncomputable def ec4604_2031_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_83 T (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_2031_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_95 P T)

@[reducible] noncomputable def ec4604_2031_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_79 ec4604_2031_1_42 (ec4604_2031_1_3 P)

@[reducible] noncomputable def ec4604_2031_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 ec4604_2031_1_42 (ec4604_2031_1_46 P)

@[reducible] noncomputable def ec4604_2031_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_94 P ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_91 (ec4604_2031_1_3 P) ec4604_2031_1_33

@[reducible] noncomputable def ec4604_2031_1_120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_60 (ec4604_2031_1_95 P T)

@[reducible] noncomputable def ec4604_2031_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_107 P)

@[reducible] noncomputable def ec4604_2031_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_119 P)

@[reducible] noncomputable def ec4604_2031_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 (ec4604_2031_1_107 P)

@[reducible] noncomputable def ec4604_2031_1_134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_78 P (ec4604_2031_1_101 T)

@[reducible] noncomputable def ec4604_2031_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_120 P T (ec4604_2031_1_46 P)

@[reducible] noncomputable def ec4604_2031_1_137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 (ec4604_2031_1_119 P)

@[reducible] noncomputable def ec4604_2031_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_133 P ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 ec4604_2031_1_111 (ec4604_2031_1_48 P)

@[reducible] noncomputable def ec4604_2031_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_94 P (ec4604_2031_1_119 P)

@[reducible] noncomputable def ec4604_2031_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_137 P ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_147 P)

@[reducible] noncomputable def ec4604_2031_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4604_2031_1_147 P)

@[reducible] noncomputable def ec4604_2031_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_60 (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)

@[reducible] noncomputable def ec4604_2031_1_161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 (ec4604_2031_1_145 P)

@[reducible] noncomputable def ec4604_2031_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_159 P T)

@[reducible] noncomputable def ec4604_2031_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_133 P (ec4604_2031_1_101 T)

@[reducible] noncomputable def ec4604_2031_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_161 P ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_94 P (ec4604_2031_1_149 P)

@[reducible] noncomputable def ec4604_2031_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_78 P (ec4604_2031_1_165 P T)

@[reducible] noncomputable def ec4604_2031_1_185 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_161 P (ec4604_2031_1_119 P)

@[reducible] noncomputable def ec4604_2031_1_186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2031_1_185 P)

@[reducible] noncomputable def ec4604_2031_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 ec4604_2031_1_128 (ec4604_2031_1_147 P)

@[reducible] noncomputable def ec4604_2031_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_186 P)

@[reducible] noncomputable def ec4604_2031_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2031_1_189 P)

@[reducible] noncomputable def ec4604_2031_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_193 P)

@[reducible] noncomputable def ec4604_2031_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_79 (ec4604_2031_1_159 P T) ec4604_2031_1_115

@[reducible] noncomputable def ec4604_2031_1_200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_60 (ec4604_2031_1_159 P T) ec4604_2031_1_127

@[reducible] noncomputable def ec4604_2031_1_205 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_200 P T)

@[reducible] noncomputable def ec4604_2031_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec4604_2031_1_200 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec4604_2031_1_214 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_161 P (ec4604_2031_1_149 P)

@[reducible] noncomputable def ec4604_2031_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_70 ec4604_2031_1_20 ec4604_2031_1_194

@[reducible] noncomputable def ec4604_2031_1_232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_60 (ec4604_2031_1_193 P) (ec4604_2031_1_95 P T)

@[reducible] noncomputable def ec4604_2031_1_236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_232 P T)

@[reducible] noncomputable def ec4604_2031_1_237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4604_2031_1_232 P T)

@[reducible] noncomputable def ec4604_2031_1_239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2031_1_60 ec4604_2031_1_114 (ec4604_2031_1_186 P)

@[reducible] noncomputable def ec4604_2031_1_242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_239 P)

@[reducible] noncomputable def ec4604_2031_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_89 m (ec4604_2031_1_232 P T)

@[reducible] noncomputable def ec4604_2031_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4604_2031_1_250 P T m)

@[reducible] noncomputable def ec4604_2031_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_88 ec4604_2031_1_17 ec4604_2031_1_228

@[reducible] noncomputable def ec4604_2031_1_258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_6 (ec4604_2031_1_250 P T m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4604_2031_1_271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_60 ec4604_2031_1_113 (ec4604_2031_1_232 P T)

@[reducible] noncomputable def ec4604_2031_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_271 P T)

@[reducible] noncomputable def ec4604_2031_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_6 (ec4604_2031_1_271 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4604_2031_1_280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec4604_2031_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec4604_2031_1_1 (ec4604_2031_1_159 P T) (ec4604_2031_1_212 P T)

@[reducible] noncomputable def ec4604_2031_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_93 ec4604_2031_1_18 ec4604_2031_1_255

@[reducible] noncomputable def ec4604_2031_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_89 m (ec4604_2031_1_271 P T)

@[reducible] noncomputable def ec4604_2031_1_301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_280 P T)

@[reducible] noncomputable def ec4604_2031_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_295 P T m)

@[reducible] noncomputable def ec4604_2031_1_348 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2031_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_31 (ec4604_2031_1_232 P T) (ec4604_2031_1_279 P T)

@[reducible] noncomputable def ec4604_2031_1_352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_54 (ec4604_2031_1_348 P T)

@[reducible] noncomputable def ec4604_2031_1_367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2031_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_31 (ec4604_2031_1_295 P T m) (ec4604_2031_1_258 P T m)

@[reducible] noncomputable def ec4604_2031_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_54 (ec4604_2031_1_367 P T m)

@[reducible] noncomputable def ec4604_2031_1_382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_99 (ec4604_2031_1_303 P T m) ec4604_2031_1_285

@[reducible] noncomputable def ec4604_2031_1_385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_100 (ec4604_2031_1_39 m) (ec4604_2031_1_382 P T m)

@[reducible] noncomputable def ec4604_2031_1_408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_106 (ec4604_2031_1_276 P T) (ec4604_2031_1_385 P T m)

@[reducible] noncomputable def ec4604_2031_1_415 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_121 (ec4604_2031_1_190 P) (ec4604_2031_1_408 P T m)

@[reducible] noncomputable def ec4604_2031_1_420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_129 (ec4604_2031_1_185 P) (ec4604_2031_1_415 P T m)

@[reducible] noncomputable def ec4604_2031_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_132 (ec4604_2031_1_163 P T) (ec4604_2031_1_420 P T m)

@[reducible] noncomputable def ec4604_2031_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_136 (ec4604_2031_1_123 P) (ec4604_2031_1_423 P T m)

@[reducible] noncomputable def ec4604_2031_1_427 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_139 (ec4604_2031_1_98 P T) (ec4604_2031_1_426 P T m)

@[reducible] noncomputable def ec4604_2031_1_431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_142 (ec4604_2031_1_236 P T) (ec4604_2031_1_427 P T m)

@[reducible] noncomputable def ec4604_2031_1_433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_150 ec4604_2031_1_16 (ec4604_2031_1_431 P T m)

@[reducible] noncomputable def ec4604_2031_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_156 (ec4604_2031_1_126 P) (ec4604_2031_1_433 P T m)

@[reducible] noncomputable def ec4604_2031_1_435 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_158 (ec4604_2031_1_67 P) (ec4604_2031_1_434 P T m)

@[reducible] noncomputable def ec4604_2031_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_162 (ec4604_2031_1_196 P) (ec4604_2031_1_435 P T m)

@[reducible] noncomputable def ec4604_2031_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_164 (ec4604_2031_1_30 P) (ec4604_2031_1_438 P T m)

@[reducible] noncomputable def ec4604_2031_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_166 (ec4604_2031_1_68 P) (ec4604_2031_1_440 P T m)

@[reducible] noncomputable def ec4604_2031_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_168 (ec4604_2031_1_189 P) (ec4604_2031_1_441 P T m)

@[reducible] noncomputable def ec4604_2031_1_444 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_171 ec4604_2031_1_19 (ec4604_2031_1_443 P T m)

@[reducible] noncomputable def ec4604_2031_1_445 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_172 (ec4604_2031_1_147 P) (ec4604_2031_1_444 P T m)

@[reducible] noncomputable def ec4604_2031_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_173 ec4604_2031_1_22 (ec4604_2031_1_445 P T m)

@[reducible] noncomputable def ec4604_2031_1_449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_176) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_176 (ec4604_2031_1_153 P) (ec4604_2031_1_446 P T m)

@[reducible] noncomputable def ec4604_2031_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_177 (ec4604_2031_1_65 P) (ec4604_2031_1_449 P T m)

@[reducible] noncomputable def ec4604_2031_1_454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_179 (ec4604_2031_1_242 P) (ec4604_2031_1_452 P T m)

@[reducible] noncomputable def ec4604_2031_1_455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_182 ec4604_2031_1_81 (ec4604_2031_1_454 P T m)

@[reducible] noncomputable def ec4604_2031_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_188 ec4604_2031_1_160 (ec4604_2031_1_455 P T m)

@[reducible] noncomputable def ec4604_2031_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_192 (ec4604_2031_1_205 P T) (ec4604_2031_1_457 P T m)

@[reducible] noncomputable def ec4604_2031_1_462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m)

@[reducible] noncomputable def ec4604_2031_1_754 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_200 P T

@[reducible] noncomputable def ec4604_2031_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_232 P T

@[reducible] noncomputable def ec4604_2031_1_760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_352 P T

@[reducible] noncomputable def ec4604_2031_1_763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_301 P T

@[reducible] noncomputable def ec4604_2031_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_279 P T

@[reducible] noncomputable def ec4604_2031_1_767 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_135 P T

@[reducible] noncomputable def ec4604_2031_1_768 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_95 P T

@[reducible] noncomputable def ec4604_2031_1_769 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec4604_2031_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_280 P T

@[reducible] noncomputable def ec4604_2031_1_770 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_159 P T

@[reducible] noncomputable def ec4604_2031_1_775 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_271 P T

@[reducible] noncomputable def ec4604_2031_1_777 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_165 P T

@[reducible] noncomputable def ec4604_2031_1_778 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_237 P T

@[reducible] noncomputable def ec4604_2031_1_780 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_134 P T

@[reducible] noncomputable def ec4604_2031_1_782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_174 P T

@[reducible] noncomputable def ec4604_2031_1_784 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_370 P T m

@[reducible] noncomputable def ec4604_2031_1_785 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_253 P T m

@[reducible] noncomputable def ec4604_2031_1_790 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_250 P T m

@[reducible] noncomputable def ec4604_2031_1_792 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_295 P T m

@[reducible] noncomputable def ec4604_2031_1_793 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_258 P T m

@[reducible] noncomputable def ec4604_2880_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.B (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2880_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_12 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_2880_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) ec4604_2880_1_28

@[reducible] noncomputable def ec4604_2880_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4604_2880_1_31

@[reducible] noncomputable def ec4604_2880_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2880_1_16

@[reducible] noncomputable def ec4604_2880_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_2880_1_1

@[reducible] noncomputable def ec4604_2880_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_33

@[reducible] noncomputable def ec4604_2880_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_2880_1_40 P)

@[reducible] noncomputable def ec4604_2880_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_5

@[reducible] noncomputable def ec4604_2880_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec4604_2880_1_4

@[reducible] noncomputable def ec4604_2880_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) ec4604_2880_1_6

@[reducible] noncomputable def ec4604_2880_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4604_2880_1_30

@[reducible] noncomputable def ec4604_2880_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_29

@[reducible] noncomputable def ec4604_2880_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_19

@[reducible] noncomputable def ec4604_2880_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_32

@[reducible] noncomputable def ec4604_2880_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) ec4604_2880_1_2

@[reducible] noncomputable def ec4604_2880_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) ec4604_2880_1_10

@[reducible] noncomputable def ec4604_2880_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_15

@[reducible] noncomputable def ec4604_2880_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) ec4604_2880_1_18

@[reducible] noncomputable def ec4604_2880_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec4604_2880_1_11

@[reducible] noncomputable def ec4604_2880_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_26 (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec4604_2880_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_26 (ec4604_2880_1_12 P)

@[reducible] noncomputable def ec4604_2880_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_46

@[reducible] noncomputable def ec4604_2880_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_55

@[reducible] noncomputable def ec4604_2880_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_49

@[reducible] noncomputable def ec4604_2880_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_58

@[reducible] noncomputable def ec4604_2880_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2880_1_44

@[reducible] noncomputable def ec4604_2880_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_62

@[reducible] noncomputable def ec4604_2880_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) ec4604_2880_1_59

@[reducible] noncomputable def ec4604_2880_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_57

@[reducible] noncomputable def ec4604_2880_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) ec4604_2880_1_53

@[reducible] noncomputable def ec4604_2880_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) ec4604_2880_1_61

@[reducible] noncomputable def ec4604_2880_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) ec4604_2880_1_42

@[reducible] noncomputable def ec4604_2880_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4604_2880_1_54

@[reducible] noncomputable def ec4604_2880_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_77 P)

@[reducible] noncomputable def ec4604_2880_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_2880_1_77 P)

@[reducible] noncomputable def ec4604_2880_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_77 P)

@[reducible] noncomputable def ec4604_2880_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_2880_1_77 P)

@[reducible] noncomputable def ec4604_2880_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_88

@[reducible] noncomputable def ec4604_2880_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_94

@[reducible] noncomputable def ec4604_2880_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_82

@[reducible] noncomputable def ec4604_2880_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_90

@[reducible] noncomputable def ec4604_2880_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec4604_2880_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_84

@[reducible] noncomputable def ec4604_2880_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_81

@[reducible] noncomputable def ec4604_2880_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec4604_2880_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949700))

@[reducible] noncomputable def ec4604_2880_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec4604_2880_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164999600))

@[reducible] noncomputable def ec4604_2880_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec4604_2880_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461344))

@[reducible] noncomputable def ec4604_2880_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 174224571863520106484209205166961745461408))

@[reducible] noncomputable def ec4604_2880_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262406148))

@[reducible] noncomputable def ec4604_2880_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_142

@[reducible] noncomputable def ec4604_2880_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949696) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949696))

@[reducible] noncomputable def ec4604_2880_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40052))

@[reducible] noncomputable def ec4604_2880_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec4604_2880_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_141

@[reducible] noncomputable def ec4604_2880_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8004))

@[reducible] noncomputable def ec4604_2880_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 426120))

@[reducible] noncomputable def ec4604_2880_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 257949708))

@[reducible] noncomputable def ec4604_2880_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_158

@[reducible] noncomputable def ec4604_2880_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_202

@[reducible] noncomputable def ec4604_2880_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec4604_2880_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec4604_2880_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_194

@[reducible] noncomputable def ec4604_2880_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec4604_2880_1_41 P) (ec4604_2880_1_108 P)

@[reducible] noncomputable def ec4604_2880_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_218

@[reducible] noncomputable def ec4604_2880_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_223

@[reducible] noncomputable def ec4604_2880_1_260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) (ec4604_2880_1_12 P) ec4604_2880_1_60

@[reducible] noncomputable def ec4604_2880_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_236

@[reducible] noncomputable def ec4604_2880_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_244

@[reducible] noncomputable def ec4604_2880_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_101 P ec4604_2880_1_134

@[reducible] noncomputable def ec4604_2880_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_92 (ec4604_2880_1_68 P) (ec4604_2880_1_9 P)

@[reducible] noncomputable def ec4604_2880_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_263

@[reducible] noncomputable def ec4604_2880_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_257

@[reducible] noncomputable def ec4604_2880_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_261

@[reducible] noncomputable def ec4604_2880_1_282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_26 (ec4604_2880_1_260 P)

@[reducible] noncomputable def ec4604_2880_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) ec4604_2880_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) ec4604_2880_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_205

@[reducible] noncomputable def ec4604_2880_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_281

@[reducible] noncomputable def ec4604_2880_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_273

@[reducible] noncomputable def ec4604_2880_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_276

@[reducible] noncomputable def ec4604_2880_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)

@[reducible] noncomputable def ec4604_2880_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_92 ec4604_2880_1_183 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_289

@[reducible] noncomputable def ec4604_2880_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (ec4604_2880_1_77 P) ec4604_2880_1_113

@[reducible] noncomputable def ec4604_2880_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2880_1_295 P)

@[reducible] noncomputable def ec4604_2880_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_286

@[reducible] noncomputable def ec4604_2880_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_290

@[reducible] noncomputable def ec4604_2880_1_311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) ec4604_2880_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) ec4604_2880_1_10 (ec4604_2880_1_77 P) ec4604_2880_1_192

@[reducible] noncomputable def ec4604_2880_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec4604_2880_1_126 (ec4604_2880_1_240 P)

@[reducible] noncomputable def ec4604_2880_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_306

@[reducible] noncomputable def ec4604_2880_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_300 P)

@[reducible] noncomputable def ec4604_2880_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_297 P)

@[reducible] noncomputable def ec4604_2880_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_307

@[reducible] noncomputable def ec4604_2880_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_296

@[reducible] noncomputable def ec4604_2880_1_329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) ec4604_2880_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) ec4604_2880_1_6 ec4604_2880_1_113 ec4604_2880_1_180

@[reducible] noncomputable def ec4604_2880_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2880_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4604_2880_1_16 (ec4604_2880_1_77 P) ec4604_2880_1_227

@[reducible] noncomputable def ec4604_2880_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) ec4604_2880_1_33 ec4604_2880_1_106 ec4604_2880_1_207

@[reducible] noncomputable def ec4604_2880_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) ec4604_2880_1_29 ec4604_2880_1_113 ec4604_2880_1_217

@[reducible] noncomputable def ec4604_2880_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_318

@[reducible] noncomputable def ec4604_2880_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec4604_2880_1_322 P)

@[reducible] noncomputable def ec4604_2880_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_325

@[reducible] noncomputable def ec4604_2880_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_326

@[reducible] noncomputable def ec4604_2880_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_92 (ec4604_2880_1_282 P)

@[reducible] noncomputable def ec4604_2880_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_343

@[reducible] noncomputable def ec4604_2880_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_340

@[reducible] noncomputable def ec4604_2880_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_338

@[reducible] noncomputable def ec4604_2880_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_92 (ec4604_2880_1_300 P)

@[reducible] noncomputable def ec4604_2880_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) (nat_lit 1) (ec4604_2880_1_322 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40120))

@[reducible] noncomputable def ec4604_2880_1_359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_349 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2880_1_359 P)

@[reducible] noncomputable def ec4604_2880_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_350

@[reducible] noncomputable def ec4604_2880_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_353

@[reducible] noncomputable def ec4604_2880_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_352

@[reducible] noncomputable def ec4604_2880_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_13 (ec4604_2880_1_297 P) ec4604_2880_1_72

@[reducible] noncomputable def ec4604_2880_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_364

@[reducible] noncomputable def ec4604_2880_1_374 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_362 P)

@[reducible] noncomputable def ec4604_2880_1_375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_92 ec4604_2880_1_312 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_2880_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_363

@[reducible] noncomputable def ec4604_2880_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_367

@[reducible] noncomputable def ec4604_2880_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2880_1_375 P)

@[reducible] noncomputable def ec4604_2880_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_372 P)

@[reducible] noncomputable def ec4604_2880_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_378

@[reducible] noncomputable def ec4604_2880_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_377

@[reducible] noncomputable def ec4604_2880_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_373

@[reducible] noncomputable def ec4604_2880_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec4604_2880_1_381 P)

@[reducible] noncomputable def ec4604_2880_1_391 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P)

@[reducible] noncomputable def ec4604_2880_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_387

@[reducible] noncomputable def ec4604_2880_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec4604_2880_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec4604_2880_1_11 ec4604_2880_1_302 ec4604_2880_1_159

@[reducible] noncomputable def ec4604_2880_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_384

@[reducible] noncomputable def ec4604_2880_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_385

theorem ec4604_2880_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Filter.Eventually.{0} Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 3) (@Nat.cast.{0} Real Real.instNatCast i)) ec4604_2880_1_24 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop.{0} Bool.false (ec4604_2880_1_313 P) (nat_lit 3) Nat ec4604_2880_1_24 (fun (x : Nat) ↦ x) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto.{0} Nat ec4604_2880_1_24)

@[reducible] noncomputable def ec4604_2880_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262406148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262406148) ec4604_2880_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262406148) ec4604_2880_1_61 (ec4604_2880_1_112 P) (ec4604_2880_1_311 P)

@[reducible] noncomputable def ec4604_2880_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_395

@[reducible] noncomputable def ec4604_2880_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec4604_2880_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec4604_2880_1_4 ec4604_2880_1_302 ec4604_2880_1_189

@[reducible] noncomputable def ec4604_2880_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4604_2880_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec4604_2880_1_31 ec4604_2880_1_302 ec4604_2880_1_182

@[reducible] noncomputable def ec4604_2880_1_413 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) ec4604_2880_1_55 (ec4604_2880_1_77 P) ec4604_2880_1_333

@[reducible] noncomputable def ec4604_2880_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949696) ec4604_2880_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949696) ec4604_2880_1_18 (ec4604_2880_1_297 P) ec4604_2880_1_195

@[reducible] noncomputable def ec4604_2880_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_2880_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec4604_2880_1_1 (ec4604_2880_1_313 P) ec4604_2880_1_199

@[reducible] noncomputable def ec4604_2880_1_421 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_15 (ec4604_2880_1_321 P) ec4604_2880_1_191

@[reducible] noncomputable def ec4604_2880_1_422 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) ec4604_2880_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) ec4604_2880_1_28 (ec4604_2880_1_322 P) ec4604_2880_1_198

@[reducible] noncomputable def ec4604_2880_1_424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_19 (ec4604_2880_1_321 P) ec4604_2880_1_190

@[reducible] noncomputable def ec4604_2880_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_32 (ec4604_2880_1_321 P) ec4604_2880_1_184

@[reducible] noncomputable def ec4604_2880_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_408

@[reducible] noncomputable def ec4604_2880_1_431 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) ec4604_2880_1_5 ec4604_2880_1_74 (ec4604_2880_1_356 P)

@[reducible] noncomputable def ec4604_2880_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_429

@[reducible] noncomputable def ec4604_2880_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394

@[reducible] noncomputable def ec4604_2880_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_2880_1_43 ec4604_2880_1_412

@[reducible] noncomputable def ec4604_2880_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949696) ec4604_2880_1_63 (ec4604_2880_1_416 P)

@[reducible] noncomputable def ec4604_2880_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409

@[reducible] noncomputable def ec4604_2880_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Helper P) (@Subtype.fintype.{0} (Fin (ec4604_2880_1_12 P)) (fun (i : Fin (ec4604_2880_1_12 P)) ↦ @Ne.{1} (Fin (ec4604_2880_1_12 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (fun (a : Fin (ec4604_2880_1_12 P)) ↦ @instDecidableNot (@Eq.{1} (Fin (ec4604_2880_1_12 P)) a (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (instDecidableEqFin (ec4604_2880_1_12 P) a (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (Fin.fintype (ec4604_2880_1_12 P)))

@[reducible] noncomputable def ec4604_2880_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_2880_1_45 (ec4604_2880_1_417 P)

@[reducible] noncomputable def ec4604_2880_1_485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262406148) ec4604_2880_1_97 (ec4604_2880_1_407 P)

@[reducible] noncomputable def ec4604_2880_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_358 (ec4604_2880_1_146 (ec4604_2880_1_68 P) (ec4604_2880_1_9 P))

@[reducible] noncomputable def ec4604_2880_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_146 (ec4604_2880_1_358 (ec4604_2880_1_68 P)) (ec4604_2880_1_9 P)

@[reducible] noncomputable def ec4604_2880_1_502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_2880_1_490 P)

@[reducible] noncomputable def ec4604_2880_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_322 P) ec4604_2880_1_315

@[reducible] noncomputable def ec4604_2880_1_526 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2880_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4604_2880_1_44 (ec4604_2880_1_297 P) (ec4604_2880_1_331 P)

@[reducible] noncomputable def ec4604_2880_1_527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949700) ec4604_2880_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949700) ec4604_2880_1_53 (ec4604_2880_1_297 P) ec4604_2880_1_329

@[reducible] noncomputable def ec4604_2880_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) ec4604_2880_1_46 ec4604_2880_1_302 ec4604_2880_1_332

@[reducible] noncomputable def ec4604_2880_1_535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8004) ec4604_2880_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8004) ec4604_2880_1_59 (ec4604_2880_1_359 P) (ec4604_2880_1_283 P)

@[reducible] noncomputable def ec4604_2880_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_57 ec4604_2880_1_113 (ec4604_2880_1_424 P)

@[reducible] noncomputable def ec4604_2880_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_62 ec4604_2880_1_113 (ec4604_2880_1_421 P)

@[reducible] noncomputable def ec4604_2880_1_567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949700) ec4604_2880_1_95 (ec4604_2880_1_527 P)

@[reducible] noncomputable def ec4604_2880_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2880_1_89 (ec4604_2880_1_526 P)

@[reducible] noncomputable def ec4604_2880_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8004) ec4604_2880_1_91 (ec4604_2880_1_535 P)

@[reducible] noncomputable def ec4604_2880_1_604 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_58 (ec4604_2880_1_295 P) (ec4604_2880_1_428 P)

@[reducible] noncomputable def ec4604_2880_1_607 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) ec4604_2880_1_49 ec4604_2880_1_302 (ec4604_2880_1_431 P)

@[reducible] noncomputable def ec4604_2880_1_611 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 257949708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 257949708) ec4604_2880_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 257949708) ec4604_2880_1_82 (ec4604_2880_1_297 P) (ec4604_2880_1_413 P)

@[reducible] noncomputable def ec4604_2880_1_630 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 257949708) ec4604_2880_1_151 (ec4604_2880_1_611 P)

@[reducible] noncomputable def ec4604_2880_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40052) ec4604_2880_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40052) ec4604_2880_1_42 (ec4604_2880_1_381 P) (ec4604_2880_1_422 P)

@[reducible] noncomputable def ec4604_2880_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_94 (ec4604_2880_1_295 P) (ec4604_2880_1_541 P)

@[reducible] noncomputable def ec4604_2880_1_648 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_90 (ec4604_2880_1_295 P) (ec4604_2880_1_542 P)

@[reducible] noncomputable def ec4604_2880_1_649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40120) ec4604_2880_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40120) ec4604_2880_1_84 (ec4604_2880_1_112 P) (ec4604_2880_1_607 P)

@[reducible] noncomputable def ec4604_2880_1_656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40052) ec4604_2880_1_99 (ec4604_2880_1_634 P)

@[reducible] noncomputable def ec4604_2880_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 426120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 426120) ec4604_2880_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 426120) ec4604_2880_1_81 (ec4604_2880_1_381 P) ec4604_2880_1_528

@[reducible] noncomputable def ec4604_2880_1_676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40120) ec4604_2880_1_160 (ec4604_2880_1_649 P)

@[reducible] noncomputable def ec4604_2880_1_684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_646 P)

@[reducible] noncomputable def ec4604_2880_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_158 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_648 P)

@[reducible] noncomputable def ec4604_2880_1_687 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_88 ec4604_2880_1_302 (ec4604_2880_1_604 P)

@[reducible] noncomputable def ec4604_2880_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 426120) ec4604_2880_1_161 (ec4604_2880_1_668 P)

@[reducible] noncomputable def ec4604_2880_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_141 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_687 P)

@[reducible] noncomputable def ec4604_2880_1_726 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_218 (ec4604_2880_1_77 P) (ec4604_2880_1_685 P)

@[reducible] noncomputable def ec4604_2880_1_728 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_194 (ec4604_2880_1_77 P) (ec4604_2880_1_684 P)

@[reducible] noncomputable def ec4604_2880_1_778 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_244 (ec4604_2880_1_313 P) (ec4604_2880_1_726 P)

@[reducible] noncomputable def ec4604_2880_1_779 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_236) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_236 (ec4604_2880_1_313 P) (ec4604_2880_1_728 P)

@[reducible] noncomputable def ec4604_2880_1_784 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_202 (ec4604_2880_1_381 P) (ec4604_2880_1_725 P)

@[reducible] noncomputable def ec4604_2880_1_823 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_2880_1_24 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_173 (ec4604_2880_1_51 (ec4604_2880_1_51 (ec4604_2880_1_51 (ec4604_2880_1_51 (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk.{0} Nat ec4604_2880_1_24 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_2880_1_313 P) (nat_lit 3) (ec4604_2880_1_26 i)) (ec4604_2880_1_401 P)) ec4604_2880_1_56) ec4604_2880_1_259) ec4604_2880_1_398) (ec4604_2880_1_51 ec4604_2880_1_398 ec4604_2880_1_398))

@[reducible] noncomputable def ec4604_2880_1_933 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_354 P (ec4604_2880_1_26 i)

@[reducible] noncomputable def ec4604_2880_1_937 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_169 (ec4604_2880_1_933 P i)

@[reducible] noncomputable def ec4604_2880_1_941 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_13 (ec4604_2880_1_933 P i) ec4604_2880_1_72

@[reducible] noncomputable def ec4604_2880_1_942 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_933 P i)

@[reducible] noncomputable def ec4604_2880_1_944 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_26 (ec4604_2880_1_937 P i)

@[reducible] noncomputable def ec4604_2880_1_947 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_321 P) (ec4604_2880_1_934 i)

@[reducible] noncomputable def ec4604_2880_1_948 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_944 P i) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_950 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i)

@[reducible] noncomputable def ec4604_2880_1_952 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_344 P (ec4604_2880_1_944 P i)

@[reducible] noncomputable def ec4604_2880_1_954 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4604_2880_1_30) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4604_2880_1_30 (ec4604_2880_1_934 i) ec4604_2880_1_166

@[reducible] noncomputable def ec4604_2880_1_956 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_941 P i)

@[reducible] noncomputable def ec4604_2880_1_957 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_941 P i) ec4604_2880_1_116

@[reducible] noncomputable def ec4604_2880_1_958 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_223 (ec4604_2880_1_934 i) (ec4604_2880_1_784 P)

@[reducible] noncomputable def ec4604_2880_1_959 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_263) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_263 (ec4604_2880_1_934 i) (ec4604_2880_1_778 P)

@[reducible] noncomputable def ec4604_2880_1_960 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_261) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_261 (ec4604_2880_1_934 i) (ec4604_2880_1_779 P)

@[reducible] noncomputable def ec4604_2880_1_961 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)

@[reducible] noncomputable def ec4604_2880_1_964 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2880_1_956 P i)

@[reducible] noncomputable def ec4604_2880_1_965 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_92 (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)

@[reducible] noncomputable def ec4604_2880_1_968 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_965 P i)

@[reducible] noncomputable def ec4604_2880_1_969 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_257 (ec4604_2880_1_112 P) (ec4604_2880_1_958 P i)

@[reducible] noncomputable def ec4604_2880_1_972 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4604_2880_1_54) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4604_2880_1_54 (ec4604_2880_1_935 i) (ec4604_2880_1_954 i)

@[reducible] noncomputable def ec4604_2880_1_973 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_273 (ec4604_2880_1_945 i) (ec4604_2880_1_959 P i)

@[reducible] noncomputable def ec4604_2880_1_974 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_281) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_281 (ec4604_2880_1_945 i) (ec4604_2880_1_960 P i)

@[reducible] noncomputable def ec4604_2880_1_979 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i)

@[reducible] noncomputable def ec4604_2880_1_982 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_276) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_276 (ec4604_2880_1_935 i) (ec4604_2880_1_969 P i)

@[reducible] noncomputable def ec4604_2880_1_985 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_290 (ec4604_2880_1_374 P) (ec4604_2880_1_982 P i)

@[reducible] noncomputable def ec4604_2880_1_986 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_286 (ec4604_2880_1_953 i) (ec4604_2880_1_974 P i)

@[reducible] noncomputable def ec4604_2880_1_987 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_289 (ec4604_2880_1_953 i) (ec4604_2880_1_973 P i)

@[reducible] noncomputable def ec4604_2880_1_989 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_307 (ec4604_2880_1_359 P) (ec4604_2880_1_985 P i)

@[reducible] noncomputable def ec4604_2880_1_992 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_325 (ec4604_2880_1_322 P) (ec4604_2880_1_989 P i)

@[reducible] noncomputable def ec4604_2880_1_994 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_296) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_296 (ec4604_2880_1_956 P i) (ec4604_2880_1_987 P i)

@[reducible] noncomputable def ec4604_2880_1_995 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_306 (ec4604_2880_1_956 P i) (ec4604_2880_1_986 P i)

@[reducible] noncomputable def ec4604_2880_1_998 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_326) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_326 (ec4604_2880_1_944 P i) (ec4604_2880_1_994 P i)

@[reducible] noncomputable def ec4604_2880_1_999 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_318 (ec4604_2880_1_944 P i) (ec4604_2880_1_995 P i)

@[reducible] noncomputable def ec4604_2880_1_1001 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_340) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_340 (ec4604_2880_1_968 P i) (ec4604_2880_1_992 P i)

@[reducible] noncomputable def ec4604_2880_1_1002 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_338) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_338 (ec4604_2880_1_372 P) (ec4604_2880_1_999 P i)

@[reducible] noncomputable def ec4604_2880_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_343 (ec4604_2880_1_372 P) (ec4604_2880_1_998 P i)

@[reducible] noncomputable def ec4604_2880_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_353) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_353 (ec4604_2880_1_941 P i) (ec4604_2880_1_1002 P i)

@[reducible] noncomputable def ec4604_2880_1_1009 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_350 (ec4604_2880_1_941 P i) (ec4604_2880_1_1003 P i)

@[reducible] noncomputable def ec4604_2880_1_1010 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_352) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_352 (ec4604_2880_1_961 P i) (ec4604_2880_1_1001 P i)

@[reducible] noncomputable def ec4604_2880_1_1011 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_364 (ec4604_2880_1_933 P i) (ec4604_2880_1_1008 P i)

@[reducible] noncomputable def ec4604_2880_1_1012 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_367) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_367 ec4604_2880_1_39 (ec4604_2880_1_1010 P i)

@[reducible] noncomputable def ec4604_2880_1_1013 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_363) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_363 (ec4604_2880_1_933 P i) (ec4604_2880_1_1009 P i)

@[reducible] noncomputable def ec4604_2880_1_1015 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_373) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_373 (ec4604_2880_1_297 P) (ec4604_2880_1_1011 P i)

@[reducible] noncomputable def ec4604_2880_1_1016 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_378) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_378 (ec4604_2880_1_391 P) (ec4604_2880_1_1012 P i)

@[reducible] noncomputable def ec4604_2880_1_1017 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_377) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_377 (ec4604_2880_1_297 P) (ec4604_2880_1_1013 P i)

@[reducible] noncomputable def ec4604_2880_1_1019 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_384) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_384 (ec4604_2880_1_294 P) (ec4604_2880_1_1016 P i)

@[reducible] noncomputable def ec4604_2880_1_1020 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_385) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_385 (ec4604_2880_1_942 P i) (ec4604_2880_1_1017 P i)

@[reducible] noncomputable def ec4604_2880_1_1021 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 174224571863520106484209205166961745461344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_387 (ec4604_2880_1_942 P i) (ec4604_2880_1_1015 P i)

@[reducible] noncomputable def ec4604_2880_1_1027 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i)

@[reducible] noncomputable def ec4604_2880_1_1028 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i)

@[reducible] noncomputable def ec4604_2880_1_1050 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_395 (ec4604_2880_1_950 P i) (ec4604_2880_1_1019 P i)

@[reducible] noncomputable def ec4604_2880_1_1051 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_408 (ec4604_2880_1_375 P) (ec4604_2880_1_1050 P i)

@[reducible] noncomputable def ec4604_2880_1_1052 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) ec4604_2880_1_429) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) ec4604_2880_1_429 (ec4604_2880_1_942 P i) (ec4604_2880_1_1051 P i)

@[reducible] noncomputable def ec4604_2880_1_1054 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)

@[reducible] noncomputable def ec4604_2880_1_1188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_968 P i

@[reducible] noncomputable def ec4604_2880_1_1192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_965 P i

@[reducible] noncomputable def ec4604_4909_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec4604_4909_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_4909_1_20 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty.{0} Nat ec4604_4909_1_7

@[reducible] noncomputable def ec4604_4909_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_4909_1_14

@[reducible] noncomputable def ec4604_4909_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) ec4604_4909_1_0

@[reducible] noncomputable def ec4604_4909_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_15

@[reducible] noncomputable def ec4604_4909_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)

@[reducible] noncomputable def ec4604_4909_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_6

@[reducible] noncomputable def ec4604_4909_1_27 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge.{0} Nat ec4604_4909_1_7

@[reducible] noncomputable def ec4604_4909_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec4604_4909_1_3

@[reducible] noncomputable def ec4604_4909_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4604_4909_1_10

@[reducible] noncomputable def ec4604_4909_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_1

@[reducible] noncomputable def ec4604_4909_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) ec4604_4909_1_2

@[reducible] noncomputable def ec4604_4909_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_18 P)

@[reducible] noncomputable def ec4604_4909_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_4909_1_18 P)

@[reducible] noncomputable def ec4604_4909_1_42 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_4909_1_25 P)

@[reducible] noncomputable def ec4604_4909_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_26

@[reducible] noncomputable def ec4604_4909_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) ec4604_4909_1_23

@[reducible] noncomputable def ec4604_4909_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_4909_1_25 P)

@[reducible] noncomputable def ec4604_4909_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_4909_1_32 P)

@[reducible] noncomputable def ec4604_4909_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_24

@[reducible] noncomputable def ec4604_4909_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_30

@[reducible] noncomputable def ec4604_4909_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec4604_4909_1_28

@[reducible] noncomputable def ec4604_4909_1_57 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_4909_1_42 P)

@[reducible] noncomputable def ec4604_4909_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_51

@[reducible] noncomputable def ec4604_4909_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_43

@[reducible] noncomputable def ec4604_4909_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_52

@[reducible] noncomputable def ec4604_4909_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_4909_1_44 (ec4604_4909_1_9 P)

@[reducible] noncomputable def ec4604_4909_1_91 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  ec4604_4909_1_27 ec4604_4909_1_20

@[reducible] noncomputable def ec4604_4909_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_85

@[reducible] noncomputable def ec4604_4909_1_93 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec4604_4909_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec4604_4909_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71303172))

@[reducible] noncomputable def ec4604_4909_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_79

@[reducible] noncomputable def ec4604_4909_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630404))

@[reducible] noncomputable def ec4604_4909_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 671091280))

@[reducible] noncomputable def ec4604_4909_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070592729506360689228317722056))

@[reducible] noncomputable def ec4604_4909_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec4604_4909_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_92

@[reducible] noncomputable def ec4604_4909_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_105

@[reducible] noncomputable def ec4604_4909_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_114

@[reducible] noncomputable def ec4604_4909_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec4604_4909_1_35 P) (ec4604_4909_1_67 e)

@[reducible] noncomputable def ec4604_4909_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_123

@[reducible] noncomputable def ec4604_4909_1_131 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  ec4604_4909_1_91 ec4604_4909_1_20

@[reducible] noncomputable def ec4604_4909_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec4604_4909_1_58 (ec4604_4909_1_46 P)

@[reducible] noncomputable def ec4604_4909_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_124

@[reducible] noncomputable def ec4604_4909_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_130

@[reducible] noncomputable def ec4604_4909_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_135

@[reducible] noncomputable def ec4604_4909_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_136

@[reducible] noncomputable def ec4604_4909_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_141

@[reducible] noncomputable def ec4604_4909_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_142

@[reducible] noncomputable def ec4604_4909_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_147

@[reducible] noncomputable def ec4604_4909_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_148

@[reducible] noncomputable def ec4604_4909_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) ec4604_4909_1_15 ec4604_4909_1_64 ec4604_4909_1_108

@[reducible] noncomputable def ec4604_4909_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_151

@[reducible] noncomputable def ec4604_4909_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_156

@[reducible] noncomputable def ec4604_4909_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_159

@[reducible] noncomputable def ec4604_4909_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_169

@[reducible] noncomputable def ec4604_4909_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) ec4604_4909_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) ec4604_4909_1_0 ec4604_4909_1_144 ec4604_4909_1_102

@[reducible] noncomputable def ec4604_4909_1_206 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  ec4604_4909_1_27 ec4604_4909_1_131 ec4604_4909_1_131

@[reducible] noncomputable def ec4604_4909_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec4604_4909_1_149 (ec4604_4909_1_126 P e)

@[reducible] noncomputable def ec4604_4909_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec4604_4909_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec4604_4909_1_10 ec4604_4909_1_146 ec4604_4909_1_93

@[reducible] noncomputable def ec4604_4909_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211

@[reducible] noncomputable def ec4604_4909_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) ec4604_4909_1_24 ec4604_4909_1_146 ec4604_4909_1_158

@[reducible] noncomputable def ec4604_4909_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec4604_4909_1_133 P) (ec4604_4909_1_210 P e)

theorem ec4604_4909_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat), @Filter.Eventually.{0} Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (nat_lit 3) (@Nat.cast.{0} Real Real.instNatCast i)) ec4604_4909_1_7 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop.{0} Bool.false (ec4604_4909_1_259 P e) (nat_lit 3) Nat ec4604_4909_1_7 (fun (x : Nat) ↦ x) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto.{0} Nat ec4604_4909_1_7)

@[reducible] noncomputable def ec4604_4909_1_279 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_4909_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec4604_4909_1_14 (ec4604_4909_1_259 P e) ec4604_4909_1_110

@[reducible] noncomputable def ec4604_4909_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_4909_1_22 (ec4604_4909_1_279 P e)

@[reducible] noncomputable def ec4604_4909_1_312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71303172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71303172) ec4604_4909_1_23) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71303172) ec4604_4909_1_23 (ec4604_4909_1_259 P e) ec4604_4909_1_200

@[reducible] noncomputable def ec4604_4909_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e)

@[reducible] noncomputable def ec4604_4909_1_367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_4909_1_7 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_91 (ec4604_4909_1_27 (ec4604_4909_1_27 (ec4604_4909_1_27 (ec4604_4909_1_27 (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk.{0} Nat ec4604_4909_1_7 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_4909_1_259 P e) (nat_lit 3) (ec4604_4909_1_8 i)) (ec4604_4909_1_275 P e)) ec4604_4909_1_20) ec4604_4909_1_131) ec4604_4909_1_206) (ec4604_4909_1_27 ec4604_4909_1_206 ec4604_4909_1_206))

@[reducible] noncomputable def ec4604_4909_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_322 P e

@[reducible] noncomputable def ec4604_4909_1_397 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_259 P e

@[reducible] noncomputable def ec4604_4909_1_399 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_44 (ec4604_4909_1_8 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_4909_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_400 i (ec4604_4909_1_18 P)

@[reducible] noncomputable def ec4604_4909_1_408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i)

@[reducible] noncomputable def ec4604_4909_1_410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_89 P (ec4604_4909_1_399 P i)

@[reducible] noncomputable def ec4604_4909_1_413 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630404) ec4604_4909_1_2) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630404) ec4604_4909_1_2 (ec4604_4909_1_398 i) ec4604_4909_1_106

@[reducible] noncomputable def ec4604_4909_1_415 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec4604_4909_1_3) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec4604_4909_1_3 (ec4604_4909_1_398 i) ec4604_4909_1_101

@[reducible] noncomputable def ec4604_4909_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_410 P i)

@[reducible] noncomputable def ec4604_4909_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_25 P) (ec4604_4909_1_408 P i)

@[reducible] noncomputable def ec4604_4909_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_1 (ec4604_4909_1_410 P i) ec4604_4909_1_109

@[reducible] noncomputable def ec4604_4909_1_425 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i)

@[reducible] noncomputable def ec4604_4909_1_427 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 671091280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 671091280) ec4604_4909_1_51) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 671091280) ec4604_4909_1_51 (ec4604_4909_1_414 i) ec4604_4909_1_255

@[reducible] noncomputable def ec4604_4909_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) (nat_lit 1) (ec4604_4909_1_408 P i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307548208595695849135857897766912000))

@[reducible] noncomputable def ec4604_4909_1_432 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i)

@[reducible] noncomputable def ec4604_4909_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_6 ec4604_4909_1_36 (ec4604_4909_1_428 P i)

@[reducible] noncomputable def ec4604_4909_1_440 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec4604_4909_1_28) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec4604_4909_1_28 (ec4604_4909_1_402 i) (ec4604_4909_1_415 i)

@[reducible] noncomputable def ec4604_4909_1_445 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i)

@[reducible] noncomputable def ec4604_4909_1_447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_26 (ec4604_4909_1_18 P) (ec4604_4909_1_436 P i)

@[reducible] noncomputable def ec4604_4909_1_449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_30 (ec4604_4909_1_406 e i) (ec4604_4909_1_423 P i)

@[reducible] noncomputable def ec4604_4909_1_451 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_43 ec4604_4909_1_146 (ec4604_4909_1_447 P i)

@[reducible] noncomputable def ec4604_4909_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_52 (ec4604_4909_1_397 P e) (ec4604_4909_1_449 P e i)

@[reducible] noncomputable def ec4604_4909_1_455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_85 (ec4604_4909_1_398 i) (ec4604_4909_1_452 P e i)

@[reducible] noncomputable def ec4604_4909_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_79 (ec4604_4909_1_409 e i) (ec4604_4909_1_451 P i)

@[reducible] noncomputable def ec4604_4909_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_105 (ec4604_4909_1_41 e) (ec4604_4909_1_456 P e i)

@[reducible] noncomputable def ec4604_4909_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_92 (ec4604_4909_1_402 i) (ec4604_4909_1_455 P e i)

@[reducible] noncomputable def ec4604_4909_1_464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_123 (ec4604_4909_1_397 P e) (ec4604_4909_1_458 P e i)

@[reducible] noncomputable def ec4604_4909_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_130) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_130 (ec4604_4909_1_398 i) (ec4604_4909_1_464 P e i)

@[reducible] noncomputable def ec4604_4909_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_114 (ec4604_4909_1_416 P i) (ec4604_4909_1_460 P e i)

@[reducible] noncomputable def ec4604_4909_1_470 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_124 (ec4604_4909_1_25 P) (ec4604_4909_1_467 P e i)

@[reducible] noncomputable def ec4604_4909_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_136 (ec4604_4909_1_402 i) (ec4604_4909_1_466 P e i)

@[reducible] noncomputable def ec4604_4909_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_135 (ec4604_4909_1_408 P i) (ec4604_4909_1_470 P e i)

@[reducible] noncomputable def ec4604_4909_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_142 (ec4604_4909_1_414 i) (ec4604_4909_1_471 P e i)

@[reducible] noncomputable def ec4604_4909_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_141 ec4604_4909_1_144 (ec4604_4909_1_477 P e i)

@[reducible] noncomputable def ec4604_4909_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_147 (ec4604_4909_1_404 e i) (ec4604_4909_1_479 P e i)

@[reducible] noncomputable def ec4604_4909_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_148 (ec4604_4909_1_416 P i) (ec4604_4909_1_478 P e i)

@[reducible] noncomputable def ec4604_4909_1_485 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_151 (ec4604_4909_1_18 P) (ec4604_4909_1_483 P e i)

@[reducible] noncomputable def ec4604_4909_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_156 (ec4604_4909_1_25 P) (ec4604_4909_1_484 P e i)

@[reducible] noncomputable def ec4604_4909_1_487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)

@[reducible] noncomputable def ec4604_4909_1_503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_159 (ec4604_4909_1_401 e i) (ec4604_4909_1_485 P e i)

@[reducible] noncomputable def ec4604_4909_1_506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_169) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) ec4604_4909_1_169 (ec4604_4909_1_417 e i) (ec4604_4909_1_503 P e i)

@[reducible] noncomputable def ec4604_4909_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)

@[reducible] noncomputable def ec4604_4909_1_566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_410 P i

@[reducible] noncomputable def ec4604_4909_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_416 P i

@[reducible] noncomputable def ec4604_4909_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_408 P i

@[reducible] noncomputable def ec4604_4909_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e : Nat) ↦ ec4604_4909_1_397 P e

@[reducible] noncomputable def ec4604_4909_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_451 P i

@[reducible] noncomputable def ec4604_4909_1_574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_4909_1_419 P i

@[reducible] noncomputable def ec4604_4909_1_581 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_503 P e i

@[reducible] noncomputable def ec4604_4909_1_595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_478 P e i

@[reducible] noncomputable def ec4604_4909_1_597 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) ec4604_4909_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_460 P e i

@[reducible] noncomputable def ec4604_5047_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_5047_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_5047_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_5047_1_7

@[reducible] noncomputable def ec4604_5047_1_16 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge.{0} Nat ec4604_5047_1_3

theorem ec4604_5047_1_17 :
    @Filter.Tendsto.{0, 0} Nat Nat (fun (x : Nat) ↦ x) ec4604_5047_1_3 ec4604_5047_1_3 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto.{0} Nat ec4604_5047_1_3

@[reducible] noncomputable def ec4604_5047_1_18 :
    (predicate : Nat → Prop) → @Filter.Eventually.{0} Nat predicate ec4604_5047_1_3 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk.{0} Nat ec4604_5047_1_3

@[reducible] noncomputable def ec4604_5047_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_5047_1_13 P)

@[reducible] noncomputable def ec4604_5047_1_20 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty.{0} Nat ec4604_5047_1_3

@[reducible] noncomputable def ec4604_5047_1_21 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_5047_1_14 P)

@[reducible] noncomputable def ec4604_5047_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_2

theorem ec4604_5047_1_23 :
    ∀ {p : Nat → Prop}, @Filter.Eventually.{0} Nat p ec4604_5047_1_3 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here.{0} Nat ec4604_5047_1_3

@[reducible] noncomputable def ec4604_5047_1_24 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_5047_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec4604_5047_1_7

@[reducible] noncomputable def ec4604_5047_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_5

@[reducible] noncomputable def ec4604_5047_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_5047_1_13 P)

@[reducible] noncomputable def ec4604_5047_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_5047_1_14 P)

@[reducible] noncomputable def ec4604_5047_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_15

@[reducible] noncomputable def ec4604_5047_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_15

theorem ec4604_5047_1_33 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P)

@[reducible] noncomputable def ec4604_5047_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15

theorem ec4604_5047_1_35 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec4604_5047_1_15 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec4604_5047_1_15

@[reducible] noncomputable def ec4604_5047_1_36 :
    Nat :=
  ec4604_5047_1_29 (nat_lit 1)

theorem ec4604_5047_1_37 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec4604_5047_1_15

@[reducible] noncomputable def ec4604_5047_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_22

theorem ec4604_5047_1_39 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec4604_5047_1_15

@[reducible] noncomputable def ec4604_5047_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_25

theorem ec4604_5047_1_41 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec4604_5047_1_15

theorem ec4604_5047_1_42 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec4604_5047_1_15), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 s ec4604_5047_1_15 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec4604_5047_1_15

@[reducible] noncomputable def ec4604_5047_1_43 :
    Nat :=
  ec4604_5047_1_30 (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_38

@[reducible] noncomputable def ec4604_5047_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_5047_1_43

@[reducible] noncomputable def ec4604_5047_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_40

@[reducible] noncomputable def ec4604_5047_1_51 :
    Nat :=
  ec4604_5047_1_30 ec4604_5047_1_7

@[reducible] noncomputable def ec4604_5047_1_52 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_36

@[reducible] noncomputable def ec4604_5047_1_53 :
    Nat :=
  ec4604_5047_1_29 ec4604_5047_1_7

@[reducible] noncomputable def ec4604_5047_1_54 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  ec4604_5047_1_16 ec4604_5047_1_20

@[reducible] noncomputable def ec4604_5047_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec4604_5047_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_50

@[reducible] noncomputable def ec4604_5047_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9147851967343802787284544))

@[reducible] noncomputable def ec4604_5047_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_47

@[reducible] noncomputable def ec4604_5047_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56668433823507639435200))

@[reducible] noncomputable def ec4604_5047_1_60 :
    Nat :=
  ec4604_5047_1_6 ec4604_5047_1_49

@[reducible] noncomputable def ec4604_5047_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_58

@[reducible] noncomputable def ec4604_5047_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec4604_5047_1_27 P) ec4604_5047_1_32

@[reducible] noncomputable def ec4604_5047_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_56

@[reducible] noncomputable def ec4604_5047_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_61

@[reducible] noncomputable def ec4604_5047_1_65 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  ec4604_5047_1_54 ec4604_5047_1_20

@[reducible] noncomputable def ec4604_5047_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_63

@[reducible] noncomputable def ec4604_5047_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_66

@[reducible] noncomputable def ec4604_5047_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_64

@[reducible] noncomputable def ec4604_5047_1_69 :
    Nat :=
  Nat.add ec4604_5047_1_52 ec4604_5047_1_51

@[reducible] noncomputable def ec4604_5047_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_68

@[reducible] noncomputable def ec4604_5047_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_67

@[reducible] noncomputable def ec4604_5047_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_70

@[reducible] noncomputable def ec4604_5047_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_70

@[reducible] noncomputable def ec4604_5047_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_71

@[reducible] noncomputable def ec4604_5047_1_77 :
    Nat :=
  ec4604_5047_1_73 (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_79 :
    Nat :=
  ec4604_5047_1_74 (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_80 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_2

@[reducible] noncomputable def ec4604_5047_1_81 :
    Nat :=
  Nat.mul (nat_lit 2) ec4604_5047_1_79

@[reducible] noncomputable def ec4604_5047_1_82 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_5047_1_77

@[reducible] noncomputable def ec4604_5047_1_83 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_2

@[reducible] noncomputable def ec4604_5047_1_84 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_77

@[reducible] noncomputable def ec4604_5047_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_75

@[reducible] noncomputable def ec4604_5047_1_86 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_80

@[reducible] noncomputable def ec4604_5047_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_85

@[reducible] noncomputable def ec4604_5047_1_88 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_22

@[reducible] noncomputable def ec4604_5047_1_89 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_22

@[reducible] noncomputable def ec4604_5047_1_90 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9444660907045721997279)) ec4604_5047_1_82

@[reducible] noncomputable def ec4604_5047_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_87

@[reducible] noncomputable def ec4604_5047_1_92 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_38

@[reducible] noncomputable def ec4604_5047_1_93 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_38

@[reducible] noncomputable def ec4604_5047_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec4604_5047_1_76 (ec4604_5047_1_26 P)

@[reducible] noncomputable def ec4604_5047_1_95 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_47

@[reducible] noncomputable def ec4604_5047_1_96 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_47

@[reducible] noncomputable def ec4604_5047_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_91

@[reducible] noncomputable def ec4604_5047_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_44 (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 160) (@instOfNatAtLeastTwo.{0} Real (nat_lit 160) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 159) (instOfNatNat (nat_lit 159))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 158) (instOfNatNat (nat_lit 158)))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec4604_5047_1_102 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_58

@[reducible] noncomputable def ec4604_5047_1_103 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_58

@[reducible] noncomputable def ec4604_5047_1_105 :
    Nat :=
  Nat.add ec4604_5047_1_60 ec4604_5047_1_69

@[reducible] noncomputable def ec4604_5047_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec4604_5047_1_101 P)

@[reducible] noncomputable def ec4604_5047_1_109 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_61

@[reducible] noncomputable def ec4604_5047_1_111 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_102

@[reducible] noncomputable def ec4604_5047_1_113 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_61

@[reducible] noncomputable def ec4604_5047_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_106 P)

@[reducible] noncomputable def ec4604_5047_1_118 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_113

@[reducible] noncomputable def ec4604_5047_1_119 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_64

@[reducible] noncomputable def ec4604_5047_1_121 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_2 ec4604_5047_1_72 ec4604_5047_1_59

@[reducible] noncomputable def ec4604_5047_1_122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4604_5047_1_116 P)

@[reducible] noncomputable def ec4604_5047_1_125 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  ec4604_5047_1_16 ec4604_5047_1_65 ec4604_5047_1_65

@[reducible] noncomputable def ec4604_5047_1_126 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_64

@[reducible] noncomputable def ec4604_5047_1_127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_5047_1_116 P)

@[reducible] noncomputable def ec4604_5047_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_5 ec4604_5047_1_78 ec4604_5047_1_57

@[reducible] noncomputable def ec4604_5047_1_131 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_5047_1_119

@[reducible] noncomputable def ec4604_5047_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_48 (ec4604_5047_1_94 P)

@[reducible] noncomputable def ec4604_5047_1_133 :
    Nat :=
  ec4604_5047_1_74 ec4604_5047_1_68

@[reducible] noncomputable def ec4604_5047_1_135 :
    Nat :=
  ec4604_5047_1_73 ec4604_5047_1_68

theorem ec4604_5047_1_136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_5047_1_132 P) → @LE.le.{0} Real Real.instLE x (ec4604_5047_1_132 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec4604_5047_1_132 P)

theorem ec4604_5047_1_137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_5047_1_132 P) (ec4604_5047_1_132 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec4604_5047_1_132 P)

theorem ec4604_5047_1_138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec4604_5047_1_132 P) → @LE.le.{0} Real Real.instLE y (ec4604_5047_1_132 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec4604_5047_1_132 P)

theorem ec4604_5047_1_139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec4604_5047_1_132 P) → And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec4604_5047_1_132 P)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec4604_5047_1_132 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec4604_5047_1_132 P) (nat_lit 1048576)

theorem ec4604_5047_1_140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true (ec4604_5047_1_132 P)

theorem ec4604_5047_1_143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) n x → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_132 P) x :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true (ec4604_5047_1_132 P)

@[reducible] noncomputable def ec4604_5047_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_44 (ec4604_5047_1_106 P)

theorem ec4604_5047_1_145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_132 P) → @LT.lt.{0} Real Real.instLT (ec4604_5047_1_132 P) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_132 P)

@[reducible] noncomputable def ec4604_5047_1_146 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_5047_1_135

@[reducible] noncomputable def ec4604_5047_1_154 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_48 (ec4604_5047_1_127 P)

@[reducible] noncomputable def ec4604_5047_1_156 :
    Nat :=
  Nat.add ec4604_5047_1_81 ec4604_5047_1_83

@[reducible] noncomputable def ec4604_5047_1_160 :
    Nat :=
  Nat.add ec4604_5047_1_89 ec4604_5047_1_83

@[reducible] noncomputable def ec4604_5047_1_162 :
    Nat :=
  Nat.add ec4604_5047_1_88 ec4604_5047_1_84

@[reducible] noncomputable def ec4604_5047_1_165 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4722366482869644165103)) ec4604_5047_1_156

theorem ec4604_5047_1_168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Filter.Eventually.{0} Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (@Nat.cast.{0} Real Real.instNatCast i)) ec4604_5047_1_3 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop.{0} Bool.true (ec4604_5047_1_132 P) (nat_lit 3) Nat ec4604_5047_1_3 (fun (x : Nat) ↦ x) ec4604_5047_1_17

@[reducible] noncomputable def ec4604_5047_1_169 :
    Nat :=
  ec4604_5047_1_8 ec4604_5047_1_160

@[reducible] noncomputable def ec4604_5047_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_5047_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_24 (ec4604_5047_1_132 P) ec4604_5047_1_55

@[reducible] noncomputable def ec4604_5047_1_172 :
    Nat :=
  Nat.add ec4604_5047_1_86 ec4604_5047_1_93

@[reducible] noncomputable def ec4604_5047_1_175 :
    Nat :=
  Nat.add ec4604_5047_1_95 ec4604_5047_1_84

@[reducible] noncomputable def ec4604_5047_1_178 :
    Nat :=
  Nat.add ec4604_5047_1_103 ec4604_5047_1_84

@[reducible] noncomputable def ec4604_5047_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627370494)) ec4604_5047_1_172

@[reducible] noncomputable def ec4604_5047_1_184 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec4604_5047_1_154 P) (ec4604_5047_1_62 P)

@[reducible] noncomputable def ec4604_5047_1_186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_34 (ec4604_5047_1_170 P)

theorem ec4604_5047_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P) ec4604_5047_1_15 (ec4604_5047_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_42 (ec4604_5047_1_170 P)

theorem ec4604_5047_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_5047_1_15 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_39 (ec4604_5047_1_170 P)

theorem ec4604_5047_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_5047_1_15 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_37 (ec4604_5047_1_170 P)

@[reducible] noncomputable def ec4604_5047_1_196 :
    Nat :=
  Nat.add ec4604_5047_1_92 ec4604_5047_1_109

@[reducible] noncomputable def ec4604_5047_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627370495)) ec4604_5047_1_196

@[reducible] noncomputable def ec4604_5047_1_200 :
    Nat :=
  Nat.add ec4604_5047_1_146 ec4604_5047_1_93

@[reducible] noncomputable def ec4604_5047_1_201 :
    Nat :=
  Nat.add ec4604_5047_1_96 ec4604_5047_1_133

theorem ec4604_5047_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Filter.Eventually.{0} Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (@Nat.cast.{0} Real Real.instNatCast i)) ec4604_5047_1_3 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop.{0} Bool.false (ec4604_5047_1_184 P) (nat_lit 3) Nat ec4604_5047_1_3 (fun (x : Nat) ↦ x) ec4604_5047_1_17

@[reducible] noncomputable def ec4604_5047_1_209 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec4604_5047_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_24 (ec4604_5047_1_184 P) ec4604_5047_1_55

@[reducible] noncomputable def ec4604_5047_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_34 (ec4604_5047_1_209 P)

@[reducible] noncomputable def ec4604_5047_1_217 :
    Nat :=
  Nat.add ec4604_5047_1_111 ec4604_5047_1_175

@[reducible] noncomputable def ec4604_5047_1_218 :
    Nat :=
  Nat.add ec4604_5047_1_131 ec4604_5047_1_162

@[reducible] noncomputable def ec4604_5047_1_220 :
    Nat :=
  ec4604_5047_1_8 ec4604_5047_1_218

@[reducible] noncomputable def ec4604_5047_1_221 :
    Nat :=
  ec4604_5047_1_6 ec4604_5047_1_217

@[reducible] noncomputable def ec4604_5047_1_225 :
    Nat :=
  Nat.add ec4604_5047_1_118 ec4604_5047_1_178

@[reducible] noncomputable def ec4604_5047_1_228 :
    Nat :=
  Nat.add ec4604_5047_1_200 ec4604_5047_1_90

@[reducible] noncomputable def ec4604_5047_1_229 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476735)) ec4604_5047_1_225

@[reducible] noncomputable def ec4604_5047_1_235 :
    Nat :=
  Nat.add ec4604_5047_1_201 ec4604_5047_1_126

@[reducible] noncomputable def ec4604_5047_1_236 :
    Nat :=
  ec4604_5047_1_6 ec4604_5047_1_235

theorem ec4604_5047_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_5047_1_94 P) (ec4604_5047_1_132 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_138 P ec4604_5047_1_46 (ec4604_5047_1_94 P) (ec4604_5047_1_137 P)

@[reducible] noncomputable def ec4604_5047_1_239 :
    Nat :=
  Nat.add ec4604_5047_1_198 ec4604_5047_1_165

@[reducible] noncomputable def ec4604_5047_1_251 :
    Nat :=
  Nat.add ec4604_5047_1_180 ec4604_5047_1_236

@[reducible] noncomputable def ec4604_5047_1_252 :
    Nat :=
  Nat.add ec4604_5047_1_169 ec4604_5047_1_239

theorem ec4604_5047_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec4604_5047_1_15 (ec4604_5047_1_170 P) ec4604_5047_1_7 ec4604_5047_1_55 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_41 (ec4604_5047_1_170 P) ec4604_5047_1_7 (ec4604_5047_1_132 P) ec4604_5047_1_55 (ec4604_5047_1_188 P)

@[reducible] noncomputable def ec4604_5047_1_259 :
    Nat :=
  Nat.add ec4604_5047_1_229 ec4604_5047_1_220

@[reducible] noncomputable def ec4604_5047_1_265 :
    Nat :=
  Nat.add ec4604_5047_1_228 ec4604_5047_1_252

@[reducible] noncomputable def ec4604_5047_1_268 :
    Nat :=
  Nat.add ec4604_5047_1_221 ec4604_5047_1_259

@[reducible] noncomputable def ec4604_5047_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.{0} Nat ec4604_5047_1_3 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_5047_1_54 (ec4604_5047_1_16 (ec4604_5047_1_16 (ec4604_5047_1_16 (ec4604_5047_1_16 (ec4604_5047_1_18 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_168 P)) (ec4604_5047_1_18 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_207 P))) ec4604_5047_1_65) ec4604_5047_1_125) (ec4604_5047_1_16 ec4604_5047_1_125 ec4604_5047_1_125))

@[reducible] noncomputable def ec4604_5047_1_271 :
    Nat :=
  Nat.add ec4604_5047_1_251 ec4604_5047_1_268

theorem ec4604_5047_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_132 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_132 P) (ec4604_5047_1_35 (ec4604_5047_1_170 P) ec4604_5047_1_105 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_5047_1_132 P) (nat_lit 0) ec4604_5047_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_5047_1_186 P)) (ec4604_5047_1_190 P ec4604_5047_1_7 (ec4604_5047_1_132 P) ec4604_5047_1_55 (ec4604_5047_1_188 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_5047_1_186 P) ec4604_5047_1_60 ec4604_5047_1_69 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_5047_1_186 P) ec4604_5047_1_49 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_5047_1_186 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_5047_1_31 (nat_lit 0) ec4604_5047_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_5047_1_186 P)) (ec4604_5047_1_189 P (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_5047_1_254 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_5047_1_186 P) ec4604_5047_1_45 (ec4604_5047_1_132 P) ec4604_5047_1_52 ec4604_5047_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_5047_1_186 P) ec4604_5047_1_31 ec4604_5047_1_36 (nat_lit 1048576) (ec4604_5047_1_190 P (nat_lit 1) ec4604_5047_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec4604_5047_1_254 P))) (ec4604_5047_1_189 P ec4604_5047_1_7 (ec4604_5047_1_132 P) ec4604_5047_1_55 (ec4604_5047_1_188 P)) (ec4604_5047_1_139 P ec4604_5047_1_31 (ec4604_5047_1_136 P ec4604_5047_1_46 (ec4604_5047_1_94 P) (ec4604_5047_1_137 P))).1)))

theorem ec4604_5047_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_16 (ec4604_5047_1_18 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_168 P)) (ec4604_5047_1_18 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec4604_5047_1_184 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_207 P))) i :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ genericMarker.1.2.1.1.1

@[reducible] noncomputable def ec4604_5047_1_283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_44 (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec4604_5047_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_5047_1_4 i) → @LE.le.{0} Real Real.instLE (ec4604_5047_1_4 i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec4604_5047_1_4 i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec4604_5047_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_283 P i)

@[reducible] noncomputable def ec4604_5047_1_289 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_283 P i)

@[reducible] noncomputable def ec4604_5047_1_290 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_144 P (ec4604_5047_1_283 P i)

@[reducible] noncomputable def ec4604_5047_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_290 P i)

@[reducible] noncomputable def ec4604_5047_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_22 (ec4604_5047_1_283 P i) ec4604_5047_1_121

@[reducible] noncomputable def ec4604_5047_1_298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_25 (ec4604_5047_1_290 P i) ec4604_5047_1_129

@[reducible] noncomputable def ec4604_5047_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_38 (ec4604_5047_1_132 P) (ec4604_5047_1_297 P i)

@[reducible] noncomputable def ec4604_5047_1_301 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_40 (ec4604_5047_1_184 P) (ec4604_5047_1_298 P i)

@[reducible] noncomputable def ec4604_5047_1_302 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_47 (ec4604_5047_1_280 i) (ec4604_5047_1_300 P i)

@[reducible] noncomputable def ec4604_5047_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_50 (ec4604_5047_1_279 i) (ec4604_5047_1_301 P i)

theorem ec4604_5047_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (ec4604_5047_1_4 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ @id.{0} (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (ec4604_5047_1_4 i)) (@ec4604_5047_1_23 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 3) (ec4604_5047_1_4 i)) (ec4604_5047_1_168 P) i (ec4604_5047_1_278 P i genericMarker).1)

theorem ec4604_5047_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec4604_5047_1_132 P) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_5047_1_3 (ec4604_5047_1_269 P) i) ↦ ec4604_5047_1_140 P (nat_lit 2) (ec4604_5047_1_4 i) (ec4604_5047_1_304 P i genericMarker)

@[reducible] noncomputable def ec4604_5047_1_308 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_58 (ec4604_5047_1_284 i) (ec4604_5047_1_302 P i)

@[reducible] noncomputable def ec4604_5047_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_56 (ec4604_5047_1_286 i) (ec4604_5047_1_303 P i)

@[reducible] noncomputable def ec4604_5047_1_312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_61 (ec4604_5047_1_293 i) (ec4604_5047_1_308 P i)

@[reducible] noncomputable def ec4604_5047_1_313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_63 (ec4604_5047_1_294 i) (ec4604_5047_1_309 P i)

@[reducible] noncomputable def ec4604_5047_1_315 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_64 (ec4604_5047_1_288 P i) (ec4604_5047_1_312 P i)

@[reducible] noncomputable def ec4604_5047_1_316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_66 (ec4604_5047_1_295 P i) (ec4604_5047_1_313 P i)

@[reducible] noncomputable def ec4604_5047_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) ec4604_5047_1_68 (ec4604_5047_1_13 P) (ec4604_5047_1_315 P i)

theorem ec4604_5047_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_70 (ec4604_5047_1_317 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)

theorem ec4604_5047_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56668433823507639435200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)

@[reducible] noncomputable def ec4604_5047_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i)

@[reducible] noncomputable def ec4604_5047_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_67 (ec4604_5047_1_116 P) (ec4604_5047_1_316 P i)

@[reducible] noncomputable def ec4604_5047_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_71 (ec4604_5047_1_289 P i) (ec4604_5047_1_326 P i)

@[reducible] noncomputable def ec4604_5047_1_332 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_75 (ec4604_5047_1_14 P) (ec4604_5047_1_331 P i)

@[reducible] noncomputable def ec4604_5047_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_85 ec4604_5047_1_12 (ec4604_5047_1_332 P i)

@[reducible] noncomputable def ec4604_5047_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_87 ec4604_5047_1_10 (ec4604_5047_1_333 P i)

@[reducible] noncomputable def ec4604_5047_1_335 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9147851967343802787284544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9147851967343802787284544) ec4604_5047_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9147851967343802787284544) ec4604_5047_1_91 ec4604_5047_1_11 (ec4604_5047_1_334 P i)

@[reducible] noncomputable def ec4604_5047_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9147851967343802787284544) ec4604_5047_1_97 (ec4604_5047_1_335 P i)

theorem ec4604_5047_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_68 (ec4604_5047_1_315 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_68 (ec4604_5047_1_13 P) (ec4604_5047_1_315 P i) (ec4604_5047_1_318 P i)

theorem ec4604_5047_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_64 (ec4604_5047_1_312 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_64 (ec4604_5047_1_288 P i) (ec4604_5047_1_312 P i) (ec4604_5047_1_351 P i)

theorem ec4604_5047_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_61 (ec4604_5047_1_308 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_61 (ec4604_5047_1_293 i) (ec4604_5047_1_308 P i) (ec4604_5047_1_353 P i)

theorem ec4604_5047_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_58 (ec4604_5047_1_302 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_58 (ec4604_5047_1_284 i) (ec4604_5047_1_302 P i) (ec4604_5047_1_354 P i)

theorem ec4604_5047_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_47 (ec4604_5047_1_300 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_320 P i ec4604_5047_1_47 (ec4604_5047_1_280 i) (ec4604_5047_1_300 P i) (ec4604_5047_1_356 P i)

theorem ec4604_5047_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56668433823507639435200) ec4604_5047_1_70 (ec4604_5047_1_317 P i) ec4604_5047_1_58 (ec4604_5047_1_302 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_356 P i

@[reducible] noncomputable def ec4604_5047_1_385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_283 P i

@[reducible] noncomputable def ec4604_5047_1_389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_300 P i

@[reducible] noncomputable def ec4604_5047_1_390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_302 P i

@[reducible] noncomputable def ec4604_5047_1_395 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_321 P i

@[reducible] noncomputable def ec4604_5047_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_308 P i

@[reducible] noncomputable def ec4604_5047_1_398 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_312 P i

@[reducible] noncomputable def ec4604_5047_1_399 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56668433823507639435200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56668433823507639435200) ec4604_5047_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_315 P i

@[reducible] noncomputable def ec4604_5047_1_409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_288 P i

@[reducible] noncomputable def ec4604_5047_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_5047_1_290 P i

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

open Hermite Filter

variable {P : ProbeParameters}
  {f : ℝ}
  {m ν : ℕ}

theorem ec85815_4185_1_746 :
    ∀ (m ν : Nat), And (@LE.le.{0} Real Real.instLE (ec85815_4185_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_22 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4185_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_22 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_21 m) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_21 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_22 ν) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_22 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_22 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_21 m) (ec85815_4185_1_22 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_21 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_22 ν)))))))) :=
  fun (m ν : Nat) ↦ ec85815_4185_1_74 m ν

theorem ec85815_6426_1_406 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_207 f) ec85815_6426_1_233) (ec85815_6426_1_207 f) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_6426_1_207 f) ec85815_6426_1_233 Bool.false (nat_lit 1) (nat_lit 2) ec85815_6426_1_253

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

lemma column_norm {σ : Type} [Finite σ] (J : ℕ) (p : MvPolynomial σ ℤ) :
    ∑ c : Mon σ J, ‖coeff c.val p‖ ≤ ‖p‖ := by
  classical
  let e : Mon σ J ↪ (σ →₀ ℕ) := ⟨Mon.val, fun _ _ ↦ Mon.ext⟩
  rw [norm_eq_sum_of_support_subset
    (show p.support ⊆ p.support ∪ Finset.univ.map e from Finset.subset_union_left)]
  exact (Finset.sum_map Finset.univ e (fun d ↦ ‖coeff d p‖)).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

theorem ec99356_1262_1_517 :
    ∀ (L : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) ec99356_1262_1_78 ec99356_1262_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_1262_1_494 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99356_1262_1_78) (Nat.mul n ec99356_1262_1_140) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_494 L) ec99356_1262_1_78 ec99356_1262_1_140

theorem ec99356_1262_1_624 :
    ∀ (L : Real), @LT.lt.{0} Real Real.instLT ec99356_1262_1_298 ec99356_1262_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_373 ec99356_1262_1_349) Bool.true :=
  fun (L : Real) ↦ ec99356_1262_1_594 L ec99356_1262_1_298 ec99356_1262_1_123 ec99356_1262_1_373 ec99356_1262_1_349 (ec99356_1262_1_590 L ec99356_1262_1_293 ec99356_1262_1_359 (nat_lit 100) (ec99356_1262_1_584 L ec99356_1262_1_98 ec99356_1262_1_293 (ec99356_1262_1_506 L) (ec99356_1262_1_606 L))) (ec99356_1262_1_593 L ec99356_1262_1_78 ec99356_1262_1_326 (nat_lit 70) (ec99356_1262_1_609 L))

theorem ec99356_1262_1_625 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_373 ec99356_1262_1_349) Bool.true :=
  fun (L : Real) ↦ ec99356_1262_1_624 L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec99356_1262_1_627 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.mul (Nat.succ (nat_lit 2)) ec99356_1262_1_497) Bool.true :=
  fun (L : Real) ↦ ec99356_1262_1_591 L ec99356_1262_1_497 Bool.true (nat_lit 2) (ec99356_1262_1_625 L)

theorem ec99356_1262_1_643 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_367 ec99356_1262_1_504) (Bool.or Bool.true Bool.true) :=
  fun (L : Real) ↦ ec99356_1262_1_595 L ec99356_1262_1_367 ec99356_1262_1_504 Bool.true Bool.true (ec99356_1262_1_591 L ec99356_1262_1_348 Bool.true (nat_lit 2789) (ec99356_1262_1_594 L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_1262_1_78 (nat_lit 0) ec99356_1262_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99356_1262_1_588 L)) (ec99356_1262_1_609 L) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99356_1262_1_627 L)

theorem ec99356_1262_1_647 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_515 ec99356_1262_1_536) (Bool.or Bool.false Bool.true) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_595 L ec99356_1262_1_515 ec99356_1262_1_536 Bool.false Bool.true (ec99356_1262_1_591 L ec99356_1262_1_509 Bool.false (nat_lit 299) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_1262_1_588 L) ec99356_1262_1_280 L ec99356_1262_1_370 ec99356_1262_1_388 (ec99356_1262_1_584 L ec99356_1262_1_148 ec99356_1262_1_280 (ec99356_1262_1_535 L) (ec99356_1262_1_605 L)) (ec99356_1262_1_603 L) hL)) (ec99356_1262_1_643 L)

theorem ec99356_1262_1_648 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) ec99356_1262_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_558 ec99356_1262_1_563) (Bool.or Bool.true Bool.false) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_595 L ec99356_1262_1_558 ec99356_1262_1_563 Bool.true Bool.false (ec99356_1262_1_647 L hL)

theorem ec99356_1262_1_649 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_558 ec99356_1262_1_563) (Bool.or Bool.true Bool.false) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_648 L hL (ec99356_1262_1_646 L)

theorem ec99356_1262_1_650 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) ec99356_1262_1_597 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_588 L) (Nat.add ec99356_1262_1_596 ec99356_1262_1_597) (Bool.or Bool.true Bool.true) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_595 L ec99356_1262_1_596 ec99356_1262_1_597 Bool.true Bool.true (ec99356_1262_1_649 L hL)

theorem ec99356_1262_1_651 :
    ∀ (L : Real), Not (ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_341 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_387 L)) :=
  fun (L : Real) (h : Not (ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99356_1262_1_341 L) (ec99356_1262_1_387 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99356_1262_1_387 L) (ec99356_1262_1_341 L) h) (ec99356_1262_1_343 L).1

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_PowerSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

variable [NeZero s]

theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) (coeff m (translate u (h * monomial I 1)))) =
      coeff m (ordShift x (ordinary h') * ordShift x (monomial I 1)) := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

variable [Fintype σ] {T : ℕ} {u E : ℝ}

/-- One prescribed polynomial at our parameters. -/
theorem encoded {b : ℝ} {j : ℕ} {R : WP σ s (ZMod p)}
    (q : MvPolynomial σ ℤ)
    (hM : Deg (wt p) (b * (T * P p s)) R)
    (hE : Deg (energy p) (E * (T * P p s)) R)
    (hf : Fintype.card σ ≤ T) (hj : 2*j ≤ T) :
    DisplacementEncoded p (2*j) (map (algebraMap ℤ (ZMod p)) (q ^ (T - 2*j)))
      ((E + 2) * (T * P p s)) ⌈b * T + 2*j*q.totalDegree⌉₊
      (C (aeval (fun i => X (i, 0)) q ^ (T * p ^ (s - 1)) * R)) := by
  let n := q.totalDegree
  have hd : (map (algebraMap ℤ (ZMod p)) q).totalDegree ≤ n :=
    Finset.sup_mono (support_map_subset ..)
  have hw : E * (T * P p s) + Fintype.card σ * P p s + P p s * ↑(2*j) ≤
      (E + 2) * (T * P p s) := by
    have := @P_nonneg p s
    linear_combination
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hf) +
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hj)
  have h := displacementEncoded_prod (b := fun _ : Unit => T) (n := fun _ => n)
    (M := b*T + T*n) (fun _ => hd)
    (by rw [Fintype.sum_unique, add_sub_cancel_right, mul_assoc]; exact hM) hE hw
  have he : b*T + T*n - ↑((T - 2*j) * n) = b*T + 2*j*n := by
    rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast <;> ring
  rw [map_pow]
  simpa only [Fintype.prod_unique, Fintype.sum_unique, he, move_base] using h

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end


