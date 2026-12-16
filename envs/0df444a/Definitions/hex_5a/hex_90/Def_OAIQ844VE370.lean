-- Prove2me | Definitions.hex_5a.hex_90.Def_OAIQ844VE370
-- name    : OAIQ844VE370
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:23:01.284485+00:00
-- url     : https://prove2.me/theorems/5a90eac7-c1b1-557d-8069-a6908a1acce8
-- title:
--   Definitions bundle OAIQ844VE370 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 83 declarations of OpenAI's Lean: 11 definitions and 72 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1623`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1628`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1629`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1631`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1635`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_409`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_575`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_604`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_663`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_668`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE359`, `OAIQ844VE360`, `OAIQ844VE361`, `OAIQ844VE362` and `OAIQ844VE364` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE376`, `OAIQ844VE377`, `OAIQ844VE378`, `OAIQ844VE379` and `OAIQ844VE380`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a4.hex_15.Def_OAIQ844VE359
import Definitions.hex_e0.hex_67.Def_OAIQ844VE360
import Definitions.hex_42.hex_9b.Def_OAIQ844VE361
import Definitions.hex_7d.hex_64.Def_OAIQ844VE362
import Definitions.hex_14.hex_3e.Def_OAIQ844VE364

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_8072_1_4288 :
    ∀ (H c B T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) ec27162_8072_1_1179 ec27162_8072_1_1742 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_1179) (Nat.mul n ec27162_8072_1_1742) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4283 H c B T ec27162_8072_1_1179 ec27162_8072_1_1742

omit g in
theorem ec27162_8072_1_4301 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4302 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4303 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4305 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1697 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4306 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4307 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4308 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4309 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4310 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4311 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4313 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4314 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4304 A D κ H c B K S T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_4304 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4319 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1674 (ec27162_8072_1_4298 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1674 (ec27162_8072_1_1410 B) (ec27162_8072_1_4298 A D κ H c B K S T) (ec27162_8072_1_4303 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4323 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1649 (ec27162_8072_1_4297 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1649 (ec27162_8072_1_1343 B) (ec27162_8072_1_4297 A D κ H c B K S T) (ec27162_8072_1_4319 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4328 :
    ∀ (H c B T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) ec27162_8072_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520 ec27162_8072_1_1065) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4275 H c B T ec27162_8072_1_1065 ec27162_8072_1_147 (ec27162_8072_1_4138 H c B) (ec27162_8072_1_4326 H c B T)

omit g in
theorem ec27162_8072_1_4329 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1626 (ec27162_8072_1_4295 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1626 (ec27162_8072_1_3957 H c) (ec27162_8072_1_4295 A D κ H c B K S T) (ec27162_8072_1_4323 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4331 :
    ∀ (H c B T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) ec27162_8072_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520 ec27162_8072_1_980) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4275 H c B T ec27162_8072_1_980 ec27162_8072_1_137 (ec27162_8072_1_4147 H c B) (ec27162_8072_1_4327 H c B T)

omit g in
theorem ec27162_8072_1_4333 :
    ∀ (H c B T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_1179) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 ec27162_8072_1_610) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4273 H c B T ec27162_8072_1_610 ec27162_8072_1_1179 (ec27162_8072_1_4146 H c B) (ec27162_8072_1_4332 H c B T)

omit g in
theorem ec27162_8072_1_4334 :
    ∀ (H c B T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) ec27162_8072_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1520 ec27162_8072_1_610) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4275 H c B T ec27162_8072_1_610 ec27162_8072_1_1179 (ec27162_8072_1_4146 H c B) (ec27162_8072_1_4332 H c B T)

omit g in
theorem ec27162_8072_1_4336 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1561 (ec27162_8072_1_4294 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1561 (ec27162_8072_1_4073 H B) (ec27162_8072_1_4294 A D κ H c B K S T) (ec27162_8072_1_4329 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4341 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1518 (ec27162_8072_1_4292 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1518 (ec27162_8072_1_4063 H c) (ec27162_8072_1_4292 A D κ H c B K S T) (ec27162_8072_1_4336 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4343 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1464 (ec27162_8072_1_4289 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1464 (ec27162_8072_1_4199 A D κ H c S) (ec27162_8072_1_4289 A D κ H c B K S T) (ec27162_8072_1_4341 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4344 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1423 (ec27162_8072_1_4287 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1423 (ec27162_8072_1_4108 H B) (ec27162_8072_1_4287 A D κ H c B K S T) (ec27162_8072_1_4343 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4345 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1370 (ec27162_8072_1_4266 A D κ H c B K S T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1370 (ec27162_8072_1_4206 A D κ H c S) (ec27162_8072_1_4266 A D κ H c B K S T) (ec27162_8072_1_4344 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4346 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1330 (ec27162_8072_1_4262 H B K T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1330 (ec27162_8072_1_4231 A D κ H c B S) (ec27162_8072_1_4262 H B K T) (ec27162_8072_1_4345 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4348 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1287 (ec27162_8072_1_4250 H B K T) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1287 (ec27162_8072_1_4053 H T) (ec27162_8072_1_4250 H B K T) (ec27162_8072_1_4346 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4349 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1259 (ec27162_8072_1_4154 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1259 (ec27162_8072_1_4190 H T) (ec27162_8072_1_4154 H B K) (ec27162_8072_1_4348 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4350 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1215 (ec27162_8072_1_4107 B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1215 H (ec27162_8072_1_4107 B K) (ec27162_8072_1_4349 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4351 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1168 (ec27162_8072_1_2674 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1168 K (ec27162_8072_1_2674 B) (ec27162_8072_1_4350 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4352 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1115 (ec27162_8072_1_2639 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1115 ec27162_8072_1_147 (ec27162_8072_1_2639 B) (ec27162_8072_1_4351 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4353 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_1037 (ec27162_8072_1_2592 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_1037 ec27162_8072_1_144 (ec27162_8072_1_2592 B) (ec27162_8072_1_4352 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4354 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_952 (ec27162_8072_1_2544 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_952 ec27162_8072_1_137 (ec27162_8072_1_2544 B) (ec27162_8072_1_4353 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4355 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_902 (ec27162_8072_1_2304 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_902 ec27162_8072_1_1493 (ec27162_8072_1_2304 B) (ec27162_8072_1_4354 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4356 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_748 (ec27162_8072_1_2113 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_748 ec27162_8072_1_135 (ec27162_8072_1_2113 B) (ec27162_8072_1_4355 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4357 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_528 (ec27162_8072_1_1989 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_528 B (ec27162_8072_1_1989 B) (ec27162_8072_1_4356 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4358 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697 ec27162_8072_1_528) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_528 B (ec27162_8072_1_1989 B) (ec27162_8072_1_4356 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4359 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_318 (ec27162_8072_1_1690 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_318 ec27162_8072_1_151 (ec27162_8072_1_1690 B) (ec27162_8072_1_4357 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4360 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_183 (ec27162_8072_1_1152 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_183 ec27162_8072_1_1179 (ec27162_8072_1_1152 B) (ec27162_8072_1_4359 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4361 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T)) ec27162_8072_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697 ec27162_8072_1_183) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_183 ec27162_8072_1_1179 (ec27162_8072_1_1152 B) (ec27162_8072_1_4359 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4362 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 170393600068157400646144396) ec27162_8072_1_1697 (ec27162_8072_1_4300 A D κ H c B K S T) ec27162_8072_1_21 ec27162_8072_1_753 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4302 A D κ H c B K S T ec27162_8072_1_21 (ec27162_8072_1_109 B) ec27162_8072_1_753 (ec27162_8072_1_4360 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4366 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add ec27162_8072_1_2756 ec27162_8072_1_2831) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) ↦ ec27162_8072_1_4286 H c B T ec27162_8072_1_2756 ec27162_8072_1_2831 Bool.true Bool.false (ec27162_8072_1_4286 H c B T ec27162_8072_1_2577 ec27162_8072_1_2555 Bool.true Bool.true (ec27162_8072_1_4286 H c B T ec27162_8072_1_2399 ec27162_8072_1_1660 Bool.false Bool.true (ec27162_8072_1_4277 H c B T ec27162_8072_1_2383 Bool.false (nat_lit 12799) (ec27162_8072_1_4282 H c B T ec27162_8072_1_1536 (ec27162_8072_1_109 B) ec27162_8072_1_1911 ec27162_8072_1_1702 (ec27162_8072_1_4273 H c B T ec27162_8072_1_1126 ec27162_8072_1_1536 (ec27162_8072_1_4131 H c B) (ec27162_8072_1_4325 H c B T)) (ec27162_8072_1_4275 H c B T ec27162_8072_1_470 (ec27162_8072_1_109 B) (ec27162_8072_1_4088 H c) (ec27162_8072_1_4335 H c B T)) (ec27162_8072_1_2945 A D κ H c B K g))) (ec27162_8072_1_4277 H c B T ec27162_8072_1_1622 Bool.true (nat_lit 246260) (ec27162_8072_1_4276 H c B T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_1566 (ec27162_8072_1_4281 H c B T) (ec27162_8072_1_4275 H c B T (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4255844)) (ec27162_8072_1_4342 H c B T)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec27162_8072_1_4286 H c B T ec27162_8072_1_1719 ec27162_8072_1_2324 Bool.false Bool.true (ec27162_8072_1_4277 H c B T ec27162_8072_1_1677 Bool.false (nat_lit 12799) (ec27162_8072_1_4284 H c B T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_416 (nat_lit 0) ec27162_8072_1_1646 (ec27162_8072_1_4281 H c B T) (ec27162_8072_1_4275 H c B T ec27162_8072_1_216 ec27162_8072_1_416 (ec27162_8072_1_4116 H c) (ec27162_8072_1_4339 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec27162_8072_1_4277 H c B T ec27162_8072_1_2315 Bool.true (nat_lit 3568) (ec27162_8072_1_4276 H c B T ec27162_8072_1_425 ec27162_8072_1_1206 ec27162_8072_1_1614 ec27162_8072_1_1770 (ec27162_8072_1_4278 H c B T ec27162_8072_1_276 ec27162_8072_1_1567 (nat_lit 69) (ec27162_8072_1_4273 H c B T (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4255844)) (ec27162_8072_1_4342 H c B T))) (ec27162_8072_1_4288 H c B T (nat_lit 100) (ec27162_8072_1_4334 H c B T)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (ec27162_8072_1_4286 H c B T ec27162_8072_1_2670 ec27162_8072_1_2696 Bool.false Bool.false (ec27162_8072_1_4286 H c B T ec27162_8072_1_2344 ec27162_8072_1_2386 Bool.false Bool.false (ec27162_8072_1_4277 H c B T ec27162_8072_1_2327 Bool.false (nat_lit 12799) (ec27162_8072_1_4280 H c B T (ec27162_8072_1_253 c) (ec27162_8072_1_138 c) ec27162_8072_1_1673 ec27162_8072_1_1776 (ec27162_8072_1_4273 H c B T ec27162_8072_1_294 (ec27162_8072_1_253 c) (ec27162_8072_1_3974 H c) (ec27162_8072_1_4337 H c B T)) (ec27162_8072_1_4273 H c B T ec27162_8072_1_821 (ec27162_8072_1_7 c) (ec27162_8072_1_4152 H c B) (ec27162_8072_1_4330 H c B T)) (ec27162_8072_1_126 c))) (ec27162_8072_1_4277 H c B T ec27162_8072_1_2376 Bool.false (nat_lit 115199) (ec27162_8072_1_4284 H c B T ec27162_8072_1_1179 ec27162_8072_1_137 ec27162_8072_1_1743 ec27162_8072_1_1817 (ec27162_8072_1_4333 H c B T) (ec27162_8072_1_4331 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))) (ec27162_8072_1_4286 H c B T ec27162_8072_1_2432 ec27162_8072_1_2486 Bool.false Bool.false (ec27162_8072_1_4277 H c B T ec27162_8072_1_2410 Bool.false (nat_lit 449) (ec27162_8072_1_4282 H c B T ec27162_8072_1_1200 ec27162_8072_1_277 ec27162_8072_1_1783 ec27162_8072_1_1918 (ec27162_8072_1_4278 H c B T ec27162_8072_1_1179 ec27162_8072_1_1743 (nat_lit 594) (ec27162_8072_1_4333 H c B T)) (ec27162_8072_1_4283 H c B T ec27162_8072_1_147 ec27162_8072_1_1872 (nat_lit 256) (ec27162_8072_1_4328 H c B T)) ec27162_8072_1_797)) (ec27162_8072_1_4277 H c B T ec27162_8072_1_2461 Bool.false (nat_lit 12799) (ec27162_8072_1_4284 H c B T ec27162_8072_1_148 ec27162_8072_1_1536 ec27162_8072_1_2007 ec27162_8072_1_1933 (ec27162_8072_1_4273 H c B T ec27162_8072_1_1202 ec27162_8072_1_148 (ec27162_8072_1_4150 H c B) (ec27162_8072_1_4322 H c B T)) (ec27162_8072_1_4275 H c B T ec27162_8072_1_1126 ec27162_8072_1_1536 (ec27162_8072_1_4131 H c B) (ec27162_8072_1_4325 H c B T)) ec27162_8072_1_2100))))

omit g in
theorem ec27162_8072_1_4367 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) ec27162_8072_1_2940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add ec27162_8072_1_2898 ec27162_8072_1_2940) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) ↦ ec27162_8072_1_4286 H c B T ec27162_8072_1_2898 ec27162_8072_1_2940 Bool.true Bool.false (ec27162_8072_1_4366 A D κ H c B K g T)

omit g in
theorem ec27162_8072_1_4417 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_4256 B T

omit g in
theorem ec27162_8072_1_4432 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_4258 B T

omit g in
theorem ec27162_8072_1_4586 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1288 (ec27162_8072_1_4248 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4321 H c B T

omit g in
theorem ec27162_8072_1_4604 :
    ∀ (H c B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1520 d) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4273 H c B T

omit g in
theorem ec27162_8072_1_4610 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4284 H c B T

omit g in
theorem ec27162_8072_1_4622 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4215 A D κ H c S

omit g in
theorem ec27162_8072_1_4664 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) (f : Real → Prop), @Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T) → @Eq.{1} Prop (f (ec27162_8072_1_4239 A D κ H c S θ L)) (f (ec27162_8072_1_4134 H T)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) ↦ ec27162_8072_1_4257 A D κ H c S θ L T

omit g in
theorem ec27162_8072_1_4887 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4582 H c B T

omit g in
theorem ec27162_8072_1_4898 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1288 (ec27162_8072_1_4248 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4586 H c B T

omit g in
theorem ec27162_8072_1_4929 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4610 H c B T

omit g in
theorem ec27162_8072_1_4939 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4622 A D κ H c S

omit g in
theorem ec27162_8072_1_5212 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4929 H c B T

omit g in
theorem ec27162_8072_1_5521 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5212 H c B T

omit g in
theorem ec27162_8072_1_5839 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5521 H c B T

omit g in
theorem ec27162_8072_1_5952 :
    ∀ (H c B T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4274 H c B T) (Nat.add k l) Bool.false :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5836 H c B T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_1623 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1462 g p

@[reducible] noncomputable def ec73979_3284_1_1628 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1493 g p

@[reducible] noncomputable def ec73979_3284_1_1629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1459 g T

@[reducible] noncomputable def ec73979_3284_1_1631 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1471 g p

@[reducible] noncomputable def ec73979_3284_1_1635 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1487 g p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_5651_1_1029 :
    Nat :=
  Nat.add ec24948_5651_1_925 ec24948_5651_1_969

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

theorem ec74239_1547_1_349 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297

theorem ec74239_1547_1_350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297

theorem ec74239_1547_1_352 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297

theorem ec74239_1547_1_365 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331

theorem ec74239_1547_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331

@[reducible] noncomputable def ec74239_1547_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367

theorem ec74239_1547_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367 ec74239_1547_1_119 ec74239_1547_1_367 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec74239_1547_1_119 ec74239_1547_1_367

theorem ec74239_1547_1_419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1547_1_409

theorem ec74239_1547_1_420 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_1547_1_409

theorem ec74239_1547_1_421 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_409

theorem ec74239_1547_1_422 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_409

theorem ec74239_1547_1_423 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_409 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_1547_1_409

theorem ec74239_1547_1_491 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_1547_1_53) ec74239_1547_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec74239_1547_1_53)) (Nat.mul n ec74239_1547_1_191) :=
  ec74239_1547_1_422 ec74239_1547_1_53 ec74239_1547_1_191

theorem ec74239_1547_1_541 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 ec74239_1547_1_44 ec74239_1547_1_244 :=
  ec74239_1547_1_352 ec74239_1547_1_44 ec74239_1547_1_30 ec74239_1547_1_244 ec74239_1547_1_348

@[reducible] noncomputable def ec74239_1547_1_575 :
    Nat :=
  ec74239_1547_1_20 ec74239_1547_1_573

theorem ec74239_1547_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 ec74239_1547_1_21 ec74239_1547_1_149 :=
  ec74239_1547_1_352 ec74239_1547_1_21 ec74239_1547_1_31 ec74239_1547_1_149 ec74239_1547_1_541

@[reducible] noncomputable def ec74239_1547_1_604 :
    Nat :=
  Nat.add ec74239_1547_1_511 ec74239_1547_1_575

@[reducible] noncomputable def ec74239_1547_1_663 :
    Nat :=
  Nat.add ec74239_1547_1_618 ec74239_1547_1_604

@[reducible] noncomputable def ec74239_1547_1_668 :
    Nat :=
  Nat.add ec74239_1547_1_629 ec74239_1547_1_663

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


