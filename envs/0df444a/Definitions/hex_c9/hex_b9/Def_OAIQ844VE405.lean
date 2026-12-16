-- Prove2me | Definitions.hex_c9.hex_b9.Def_OAIQ844VE405
-- name    : OAIQ844VE405
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:07:26.937843+00:00
-- url     : https://prove2.me/theorems/c9b98101-9e3f-5bad-94f2-60cabd079a49
-- title:
--   Definitions bundle OAIQ844VE405 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 372 declarations of OpenAI's Lean: 372 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE395` and `OAIQ844VE396` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE410`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_cf.hex_d2.Def_OAIQ844VE395
import Definitions.hex_f0.hex_98.Def_OAIQ844VE396

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_3176_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 388212548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 388212548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 388212548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_327 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 388212548) ec74239_3176_1_327 (ec74239_3176_1_884 P)

theorem ec74239_3176_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_903 P)

theorem ec74239_3176_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_903 P)

theorem ec74239_3176_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_3176_1_903 P)

theorem ec74239_3176_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_3176_1_903 P)

theorem ec74239_3176_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_3176_1_903 P)

theorem ec74239_3176_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_3176_1_903 P)

theorem ec74239_3176_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_3176_1_903 P)

theorem ec74239_3176_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_903 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_903 P)

theorem ec74239_3176_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec74239_3176_1_96 (ec74239_3176_1_583 P) ec74239_3176_1_0 ec74239_3176_1_216 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_624 P ec74239_3176_1_0 ec74239_3176_1_366 ec74239_3176_1_216 (ec74239_3176_1_838 P)

theorem ec74239_3176_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_542 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_3176_1_72 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_3176_1_72 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_3176_1_542 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec74239_3176_1_533 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_474 P) (ec74239_3176_1_785 P)))

theorem ec74239_3176_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_317) ec74239_3176_1_394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec74239_3176_1_317)) (Nat.mul n ec74239_3176_1_394) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_912 P ec74239_3176_1_317 ec74239_3176_1_394

theorem ec74239_3176_1_943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec74239_3176_1_162 ec74239_3176_1_486) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_162 (nat_lit 1)) :=
  ec74239_3176_1_556 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec74239_3176_1_924

theorem ec74239_3176_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_3176_1_166 (ec74239_3176_1_676 P) ec74239_3176_1_64 ec74239_3176_1_337 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_700 P ec74239_3176_1_64 (ec74239_3176_1_322 P) ec74239_3176_1_337 (ec74239_3176_1_895 P)

theorem ec74239_3176_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec74239_3176_1_166 (ec74239_3176_1_676 P) ec74239_3176_1_13 ec74239_3176_1_187 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_700 P ec74239_3176_1_13 ec74239_3176_1_131 ec74239_3176_1_187 (ec74239_3176_1_953 P)

theorem ec74239_3176_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_386 (ec74239_3176_1_970 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)

theorem ec74239_3176_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)

theorem ec74239_3176_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)

theorem ec74239_3176_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6788401819125114995984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6788401819125114995984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6788401819125114995984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)

theorem ec74239_3176_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_3176_1_975 P C)

theorem ec74239_3176_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec74239_3176_1_166 (ec74239_3176_1_676 P)) ec74239_3176_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_166 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_3176_1_702 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec74239_3176_1_968 P)

theorem ec74239_3176_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_378 (ec74239_3176_1_963 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_378 (ec74239_3176_1_73 P) (ec74239_3176_1_963 P C) (ec74239_3176_1_974 P C)

theorem ec74239_3176_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)

theorem ec74239_3176_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)

theorem ec74239_3176_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)

theorem ec74239_3176_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 63759253825652) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 63759253825652) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 63759253825652) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)

theorem ec74239_3176_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_1043 P C)

theorem ec74239_3176_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_356 (ec74239_3176_1_958 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_356 (ec74239_3176_1_419 P) (ec74239_3176_1_958 P C) (ec74239_3176_1_1028 P C)

theorem ec74239_3176_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_344 (ec74239_3176_1_951 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_344 (ec74239_3176_1_40 P) (ec74239_3176_1_951 P C) (ec74239_3176_1_1059 P C)

theorem ec74239_3176_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_334 (ec74239_3176_1_942 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_334 (ec74239_3176_1_159 P) (ec74239_3176_1_942 P C) (ec74239_3176_1_1064 P C)

theorem ec74239_3176_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_318 (ec74239_3176_1_921 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_318 (ec74239_3176_1_484 P) (ec74239_3176_1_921 P C) (ec74239_3176_1_1070 P C)

theorem ec74239_3176_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_298 (ec74239_3176_1_857 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_298 (ec74239_3176_1_559 P C) (ec74239_3176_1_857 P C) (ec74239_3176_1_1072 P C)

theorem ec74239_3176_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_643 (ec74239_3176_1_1039 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_643 ec74239_3176_1_44 (ec74239_3176_1_1039 P C) (ec74239_3176_1_1045 P C)

theorem ec74239_3176_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_643) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_643 ec74239_3176_1_44 (ec74239_3176_1_1039 P C) (ec74239_3176_1_1045 P C)

theorem ec74239_3176_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_281 (ec74239_3176_1_844 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_281 (ec74239_3176_1_132 P C) (ec74239_3176_1_844 P C) (ec74239_3176_1_1073 P C)

theorem ec74239_3176_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_263 (ec74239_3176_1_815 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_263 (ec74239_3176_1_294 P) (ec74239_3176_1_815 P C) (ec74239_3176_1_1076 P C)

theorem ec74239_3176_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_254 (ec74239_3176_1_761 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_254 (ec74239_3176_1_385 P C) (ec74239_3176_1_761 P C) (ec74239_3176_1_1077 P C)

theorem ec74239_3176_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 ec74239_3176_1_200) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C ec74239_3176_1_200 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_733 P C) (ec74239_3176_1_1078 P C)

theorem ec74239_3176_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_200 (ec74239_3176_1_733 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_200 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_733 P C) (ec74239_3176_1_1078 P C)

theorem ec74239_3176_1_1082 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_3176_1_545 (Nat.add ec74239_3176_1_415 ec74239_3176_1_692) (Bool.or Bool.true Bool.true) :=
  ec74239_3176_1_566 ec74239_3176_1_415 ec74239_3176_1_692 Bool.true Bool.true (ec74239_3176_1_560 ec74239_3176_1_389 Bool.true (nat_lit 38399) (ec74239_3176_1_563 ec74239_3176_1_129 ec74239_3176_1_75 ec74239_3176_1_239 ec74239_3176_1_282 (ec74239_3176_1_649 (nat_lit 69) ec74239_3176_1_943) (ec74239_3176_1_561 ec74239_3176_1_44 ec74239_3176_1_272 (nat_lit 100) (ec74239_3176_1_546 ec74239_3176_1_55 ec74239_3176_1_44 ec74239_3176_1_310 ec74239_3176_1_802)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec74239_3176_1_104 ec74239_3176_1_518 (Nat.add ec74239_3176_1_348 ec74239_3176_1_371) ec74239_3176_1_129 ec74239_3176_1_75 (Nat.mul (nat_lit 69) ec74239_3176_1_160) (Nat.mul (nat_lit 100) ec74239_3176_1_250) (ec74239_3176_1_585 ec74239_3176_1_83 ec74239_3176_1_160 (nat_lit 69) (ec74239_3176_1_570 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_3176_1_883)) (ec74239_3176_1_587 ec74239_3176_1_44 ec74239_3176_1_250 (nat_lit 100) (ec74239_3176_1_575 ec74239_3176_1_48 ec74239_3176_1_44 ec74239_3176_1_439 ec74239_3176_1_577)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_3176_1_579 ec74239_3176_1_348 ec74239_3176_1_371 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_579 ec74239_3176_1_129 ec74239_3176_1_331 ec74239_3176_1_191 ec74239_3176_1_229 (ec74239_3176_1_587 ec74239_3176_1_83 ec74239_3176_1_158 (nat_lit 69) (ec74239_3176_1_575 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec74239_3176_1_883)) (ec74239_3176_1_585 ec74239_3176_1_317 ec74239_3176_1_202 (nat_lit 100) (ec74239_3176_1_570 ec74239_3176_1_18 ec74239_3176_1_317 ec74239_3176_1_205 ec74239_3176_1_810)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_3176_1_579 ec74239_3176_1_349 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_3176_1_579 ec74239_3176_1_317 ec74239_3176_1_44 ec74239_3176_1_206 ec74239_3176_1_241 (ec74239_3176_1_575 ec74239_3176_1_18 ec74239_3176_1_317 ec74239_3176_1_205 ec74239_3176_1_810) (ec74239_3176_1_570 ec74239_3176_1_48 ec74239_3176_1_44 ec74239_3176_1_439 ec74239_3176_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec74239_3176_1_566 ec74239_3176_1_436 ec74239_3176_1_534 Bool.true Bool.false (ec74239_3176_1_560 ec74239_3176_1_409 Bool.true (nat_lit 99) (ec74239_3176_1_563 ec74239_3176_1_124 ec74239_3176_1_76 ec74239_3176_1_236 ec74239_3176_1_300 (ec74239_3176_1_649 (nat_lit 61479) ec74239_3176_1_943) (ec74239_3176_1_561 ec74239_3176_1_36 ec74239_3176_1_290 (nat_lit 6400) (ec74239_3176_1_546 ec74239_3176_1_113 ec74239_3176_1_36 ec74239_3176_1_391 ec74239_3176_1_551)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec74239_3176_1_115 ec74239_3176_1_393 (Nat.add ec74239_3176_1_380 ec74239_3176_1_383) ec74239_3176_1_124 ec74239_3176_1_76 (Nat.mul (nat_lit 61479) ec74239_3176_1_167) (Nat.mul (nat_lit 6400) ec74239_3176_1_184) (ec74239_3176_1_467 ec74239_3176_1_83 ec74239_3176_1_167 (nat_lit 61479) (ec74239_3176_1_461 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec74239_3176_1_817)) (ec74239_3176_1_466 ec74239_3176_1_36 ec74239_3176_1_184 (nat_lit 6400) (ec74239_3176_1_460 ec74239_3176_1_1 ec74239_3176_1_36 ec74239_3176_1_194 ec74239_3176_1_743)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_3176_1_459 ec74239_3176_1_380 ec74239_3176_1_383 Bool.true Bool.false (ec74239_3176_1_470 ec74239_3176_1_363 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_459 ec74239_3176_1_126 ec74239_3176_1_82 ec74239_3176_1_197 ec74239_3176_1_264 (ec74239_3176_1_466 ec74239_3176_1_83 ec74239_3176_1_148 (nat_lit 20493) (ec74239_3176_1_460 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec74239_3176_1_817)) (ec74239_3176_1_467 ec74239_3176_1_43 ec74239_3176_1_237 (nat_lit 12800) (ec74239_3176_1_461 ec74239_3176_1_67 ec74239_3176_1_43 ec74239_3176_1_311 ec74239_3176_1_463)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec74239_3176_1_106 ec74239_3176_1_515 (Nat.add ec74239_3176_1_372 ec74239_3176_1_399) ec74239_3176_1_126 ec74239_3176_1_82 (Nat.mul (nat_lit 20493) ec74239_3176_1_152) (Nat.mul (nat_lit 12800) ec74239_3176_1_242) (ec74239_3176_1_586 ec74239_3176_1_83 ec74239_3176_1_152 (nat_lit 20493) (ec74239_3176_1_574 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_3176_1_882)) (ec74239_3176_1_588 ec74239_3176_1_43 ec74239_3176_1_242 (nat_lit 12800) (ec74239_3176_1_578 ec74239_3176_1_59 ec74239_3176_1_43 ec74239_3176_1_443 ec74239_3176_1_572)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_3176_1_581 ec74239_3176_1_372 ec74239_3176_1_399 Bool.true Bool.false (ec74239_3176_1_584 ec74239_3176_1_346 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_581 ec74239_3176_1_129 ec74239_3176_1_331 ec74239_3176_1_215 ec74239_3176_1_253 (ec74239_3176_1_588 ec74239_3176_1_83 ec74239_3176_1_164 (nat_lit 69) (ec74239_3176_1_578 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec74239_3176_1_882)) (ec74239_3176_1_586 ec74239_3176_1_317 ec74239_3176_1_219 (nat_lit 100) (ec74239_3176_1_574 ec74239_3176_1_16 ec74239_3176_1_317 ec74239_3176_1_221 ec74239_3176_1_809)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec74239_3176_1_584 ec74239_3176_1_379 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec74239_3176_1_581 ec74239_3176_1_329 ec74239_3176_1_78 ec74239_3176_1_234 ec74239_3176_1_270 (ec74239_3176_1_588 ec74239_3176_1_317 ec74239_3176_1_209 (nat_lit 594) (ec74239_3176_1_578 ec74239_3176_1_16 ec74239_3176_1_317 ec74239_3176_1_221 ec74239_3176_1_809)) (ec74239_3176_1_586 ec74239_3176_1_43 ec74239_3176_1_233 (nat_lit 256) (ec74239_3176_1_574 ec74239_3176_1_59 ec74239_3176_1_43 ec74239_3176_1_443 ec74239_3176_1_572)) ec74239_3176_1_228)))))) (ec74239_3176_1_470 ec74239_3176_1_359 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_3176_1_459 ec74239_3176_1_77 ec74239_3176_1_36 ec74239_3176_1_277 ec74239_3176_1_208 (ec74239_3176_1_466 ec74239_3176_1_43 ec74239_3176_1_232 (nat_lit 6) (ec74239_3176_1_460 ec74239_3176_1_67 ec74239_3176_1_43 ec74239_3176_1_311 ec74239_3176_1_463)) (ec74239_3176_1_461 ec74239_3176_1_1 ec74239_3176_1_36 ec74239_3176_1_194 ec74239_3176_1_743) ec74239_3176_1_137)))))) (ec74239_3176_1_560 ec74239_3176_1_522 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_3176_1_545 ec74239_3176_1_199 ec74239_3176_1_39 ec74239_3176_1_427 ec74239_3176_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec74239_3176_1_545 ec74239_3176_1_70 ec74239_3176_1_36 ec74239_3176_1_283 ec74239_3176_1_284 (ec74239_3176_1_567 ec74239_3176_1_44 ec74239_3176_1_267 (nat_lit 6) (ec74239_3176_1_556 ec74239_3176_1_55 ec74239_3176_1_44 ec74239_3176_1_310 ec74239_3176_1_802)) (ec74239_3176_1_556 ec74239_3176_1_113 ec74239_3176_1_36 ec74239_3176_1_391 ec74239_3176_1_551)) (ec74239_3176_1_546 ec74239_3176_1_24 ec74239_3176_1_39 ec74239_3176_1_198 ec74239_3176_1_869) ec74239_3176_1_227)))

theorem ec74239_3176_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 220) ec74239_3176_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_979 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_482 (nat_lit 220) (ec74239_3176_1_977 P C ec74239_3176_1_200 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_733 P C) (ec74239_3176_1_1078 P C))

theorem ec74239_3176_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 128) ec74239_3176_1_478) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec74239_3176_1_975 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_478 (nat_lit 128) (ec74239_3176_1_1079 P C)

theorem ec74239_3176_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_309 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 ec74239_3176_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_977 P C ec74239_3176_1_163 (ec74239_3176_1_309 P) (ec74239_3176_1_648 P C) (ec74239_3176_1_1080 P C)

theorem ec74239_3176_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (ec74239_3176_1_309 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 ec74239_3176_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C ec74239_3176_1_163 (ec74239_3176_1_309 P) (ec74239_3176_1_648 P C) (ec74239_3176_1_1080 P C)

theorem ec74239_3176_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_163 (ec74239_3176_1_648 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_163 (ec74239_3176_1_309 P) (ec74239_3176_1_648 P C) (ec74239_3176_1_1080 P C)

theorem ec74239_3176_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 ec74239_3176_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_977 P C ec74239_3176_1_102 (ec74239_3176_1_4 P) (ec74239_3176_1_602 P C) (ec74239_3176_1_1088 P C)

theorem ec74239_3176_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (ec74239_3176_1_4 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 ec74239_3176_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C ec74239_3176_1_102 (ec74239_3176_1_4 P) (ec74239_3176_1_602 P C) (ec74239_3176_1_1088 P C)

theorem ec74239_3176_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_102 (ec74239_3176_1_602 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_102 (ec74239_3176_1_4 P) (ec74239_3176_1_602 P C) (ec74239_3176_1_1088 P C)

theorem ec74239_3176_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_478 → @LE.le.{0} Real Real.instLE (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_471 ec74239_3176_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_985 P C (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_471 ec74239_3176_1_478 (ec74239_3176_1_1086 P C)

theorem ec74239_3176_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1065 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1071 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_1065 ec74239_3176_1_1071

theorem ec74239_3176_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 63759253825652) ec74239_3176_1_647 (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071)

theorem ec74239_3176_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1065 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1071 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1094 P C Bool.true

theorem ec74239_3176_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1065 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1071 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1065 ec74239_3176_1_1071) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1096 P C Bool.true

theorem ec74239_3176_1_1098 :
    @LT.lt.{0} Real Real.instLT ec74239_3176_1_128 ec74239_3176_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec74239_3176_1_162 ec74239_3176_1_486 (Nat.add ec74239_3176_1_415 ec74239_3176_1_692) ec74239_3176_1_128 ec74239_3176_1_85 (Nat.mul (nat_lit 3519) ec74239_3176_1_183) (Nat.mul (nat_lit 256) ec74239_3176_1_244) (ec74239_3176_1_561 ec74239_3176_1_83 ec74239_3176_1_183 (nat_lit 3519) (ec74239_3176_1_546 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec74239_3176_1_924)) (ec74239_3176_1_567 ec74239_3176_1_39 ec74239_3176_1_244 (nat_lit 256) (ec74239_3176_1_556 ec74239_3176_1_24 ec74239_3176_1_39 ec74239_3176_1_198 ec74239_3176_1_869)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec74239_3176_1_1082

theorem ec74239_3176_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P))) ec74239_3176_1_457 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec74239_3176_1_975 P C) (ec74239_3176_1_4 P) ec74239_3176_1_457 (ec74239_3176_1_1091 P C)

theorem ec74239_3176_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_56 (ec74239_3176_1_508 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_56 (ec74239_3176_1_110 P C) (ec74239_3176_1_508 P) (ec74239_3176_1_1092 P C)

theorem ec74239_3176_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (ec74239_3176_1_110 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 ec74239_3176_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C ec74239_3176_1_56 (ec74239_3176_1_110 P C) (ec74239_3176_1_508 P) (ec74239_3176_1_1092 P C)

theorem ec74239_3176_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_110 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 ec74239_3176_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_977 P C ec74239_3176_1_56 (ec74239_3176_1_110 P C) (ec74239_3176_1_508 P) (ec74239_3176_1_1092 P C)

theorem ec74239_3176_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_637 (ec74239_3176_1_1037 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_637 (ec74239_3176_1_142 P C) (ec74239_3176_1_1037 P C) (ec74239_3176_1_1074 P C)

theorem ec74239_3176_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_142 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_637 (ec74239_3176_1_142 P C) (ec74239_3176_1_1037 P C) (ec74239_3176_1_1074 P C)

theorem ec74239_3176_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_142 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_637 (ec74239_3176_1_142 P C) (ec74239_3176_1_1037 P C) (ec74239_3176_1_1074 P C)

theorem ec74239_3176_1_1106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_3176_1_611 (Nat.add ec74239_3176_1_190 ec74239_3176_1_269) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec74239_3176_1_611 ec74239_3176_1_128 ec74239_3176_1_85 ec74239_3176_1_190 ec74239_3176_1_269 (ec74239_3176_1_617 ec74239_3176_1_83 ec74239_3176_1_150 (nat_lit 3519) (ec74239_3176_1_608 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec74239_3176_1_914)) (ec74239_3176_1_616 ec74239_3176_1_39 ec74239_3176_1_257 (nat_lit 256) (ec74239_3176_1_609 ec74239_3176_1_53 ec74239_3176_1_39 ec74239_3176_1_477 ec74239_3176_1_612)) ec74239_3176_1_1098

theorem ec74239_3176_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_395 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 ec74239_3176_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_977 P C ec74239_3176_1_17 (ec74239_3176_1_395 P) ec74239_3176_1_193 (ec74239_3176_1_1100 P C)

theorem ec74239_3176_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (ec74239_3176_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 ec74239_3176_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C ec74239_3176_1_17 (ec74239_3176_1_395 P) ec74239_3176_1_193 (ec74239_3176_1_1100 P C)

theorem ec74239_3176_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) ec74239_3176_1_17 ec74239_3176_1_193 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_976 P C ec74239_3176_1_17 (ec74239_3176_1_395 P) ec74239_3176_1_193 (ec74239_3176_1_1100 P C)

theorem ec74239_3176_1_1110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_3176_1_611 ec74239_3176_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_3176_1_611 (Nat.add ec74239_3176_1_355 ec74239_3176_1_368) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec74239_3176_1_611 ec74239_3176_1_355 ec74239_3176_1_368 Bool.true Bool.false ec74239_3176_1_1106

theorem ec74239_3176_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (ec74239_3176_1_73 P) ec74239_3176_1_606 → @Eq.{1} Real (ec74239_3176_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_457 ec74239_3176_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_986 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P)) (ec74239_3176_1_73 P) ec74239_3176_1_457 ec74239_3176_1_606 (ec74239_3176_1_1099 P C)

theorem ec74239_3176_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (ec74239_3176_1_559 P C) ec74239_3176_1_531 → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_110 P C) (ec74239_3176_1_559 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_446 ec74239_3176_1_531) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_984 P C (ec74239_3176_1_110 P C) (ec74239_3176_1_559 P C) ec74239_3176_1_446 ec74239_3176_1_531 (ec74239_3176_1_1102 P C)

theorem ec74239_3176_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P)) (ec74239_3176_1_400 ec74239_3176_1_102) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6788401819125114995984) ec74239_3176_1_386 (Nat.add (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) (Nat.mul (Nat.succ n) (Nat.add (ec74239_3176_1_400 ec74239_3176_1_102) (Nat.mul (nat_lit 128) ec74239_3176_1_478))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) (Nat.mul (nat_lit 128) ec74239_3176_1_478) (ec74239_3176_1_400 ec74239_3176_1_102) (ec74239_3176_1_1085 P C)

theorem ec74239_3176_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_386 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_977 P C (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6788401819125114995984)) (ec74239_3176_1_1109 P C)

theorem ec74239_3176_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) ec74239_3176_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_386 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_978 P C (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6788401819125114995984)) (ec74239_3176_1_1109 P C)

theorem ec74239_3176_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (ec74239_3176_1_63 P) ec74239_3176_1_505 → @Eq.{1} Real (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_423 ec74239_3176_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_981 P C (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) ec74239_3176_1_423 ec74239_3176_1_505 (ec74239_3176_1_1107 P C)

theorem ec74239_3176_1_1118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_3176_1_611 (Nat.add ec74239_3176_1_355 ec74239_3176_1_368) (Bool.or Bool.true Bool.false) :=
  ec74239_3176_1_1110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_3176_1_611 ec74239_3176_1_351 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec74239_3176_1_611 ec74239_3176_1_39 ec74239_3176_1_366 ec74239_3176_1_243 ec74239_3176_1_220 (ec74239_3176_1_608 ec74239_3176_1_53 ec74239_3176_1_39 ec74239_3176_1_477 ec74239_3176_1_612) (ec74239_3176_1_609 ec74239_3176_1_0 ec74239_3176_1_366 ec74239_3176_1_216 ec74239_3176_1_826) ec74239_3176_1_540))

theorem ec74239_3176_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec74239_3176_1_83)) (Nat.mul (nat_lit 18446744073709551616) ec74239_3176_1_405) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_979 P C ec74239_3176_1_83 ec74239_3176_1_405 (nat_lit 18446744073709551616) (ec74239_3176_1_1115 P C)

theorem ec74239_3176_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_484 P) (ec74239_3176_1_458 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_537 ec74239_3176_1_756) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_981 P C (ec74239_3176_1_484 P) (ec74239_3176_1_458 P) ec74239_3176_1_537 ec74239_3176_1_756 (ec74239_3176_1_977 P C ec74239_3176_1_318 (ec74239_3176_1_484 P) (ec74239_3176_1_921 P C) (ec74239_3176_1_1070 P C)) (ec74239_3176_1_987 P C (ec74239_3176_1_419 P) (ec74239_3176_1_40 P) ec74239_3176_1_590 ec74239_3176_1_573 (ec74239_3176_1_978 P C ec74239_3176_1_356 (ec74239_3176_1_419 P) (ec74239_3176_1_958 P C) (ec74239_3176_1_1028 P C)) (ec74239_3176_1_978 P C ec74239_3176_1_344 (ec74239_3176_1_40 P) (ec74239_3176_1_951 P C) (ec74239_3176_1_1059 P C)))

theorem ec74239_3176_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C)) (Nat.add ec74239_3176_1_539 ec74239_3176_1_526) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_987 P C (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C) ec74239_3176_1_539 ec74239_3176_1_526 (ec74239_3176_1_978 P C ec74239_3176_1_318 (ec74239_3176_1_484 P) (ec74239_3176_1_921 P C) (ec74239_3176_1_1070 P C)) (ec74239_3176_1_978 P C ec74239_3176_1_281 (ec74239_3176_1_132 P C) (ec74239_3176_1_844 P C) (ec74239_3176_1_1073 P C))

theorem ec74239_3176_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_4 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_457 ec74239_3176_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1112 P C (ec74239_3176_1_978 P C ec74239_3176_1_378 (ec74239_3176_1_73 P) (ec74239_3176_1_963 P C) (ec74239_3176_1_974 P C))

theorem ec74239_3176_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_457 ec74239_3176_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1123 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec74239_3176_1_4 P))

theorem ec74239_3176_1_1125 :
    @LT.lt.{0} Real Real.instLT ec74239_3176_1_128 ec74239_3176_1_374 :=
  ec74239_3176_1_155 ec74239_3176_1_543 ec74239_3176_1_562 ec74239_3176_1_128 ec74239_3176_1_374 ec74239_3176_1_211 ec74239_3176_1_249 (ec74239_3176_1_616 ec74239_3176_1_83 ec74239_3176_1_153 (nat_lit 3519) (ec74239_3176_1_609 (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec74239_3176_1_914)) (ec74239_3176_1_617 ec74239_3176_1_366 ec74239_3176_1_203 (nat_lit 256) (ec74239_3176_1_608 ec74239_3176_1_0 ec74239_3176_1_366 ec74239_3176_1_216 ec74239_3176_1_826)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec74239_3176_1_1118

theorem ec74239_3176_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add (nat_lit 0) ec74239_3176_1_414) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_984 P C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 (nat_lit 0) ec74239_3176_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_3176_1_975 P C)) (ec74239_3176_1_1116 P C)

theorem ec74239_3176_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add (nat_lit 0) ec74239_3176_1_414) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1126 P C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_3176_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_537 ec74239_3176_1_756) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1120 P C (ec74239_3176_1_825 P)

theorem ec74239_3176_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (ec74239_3176_1_309 P) ec74239_3176_1_468 → @LT.lt.{0} Real Real.instLT ec74239_3176_1_122 (ec74239_3176_1_309 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_428 ec74239_3176_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_984 P C ec74239_3176_1_122 (ec74239_3176_1_309 P) ec74239_3176_1_428 ec74239_3176_1_468 (ec74239_3176_1_1119 P C)

theorem ec74239_3176_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_40 P)) ec74239_3176_1_770 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P))) (Nat.add ec74239_3176_1_796 ec74239_3176_1_770) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P) ec74239_3176_1_796 ec74239_3176_1_770 (ec74239_3176_1_1104 P C)

theorem ec74239_3176_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.mul (Nat.succ (nat_lit 1697100454781278748671)) ec74239_3176_1_431) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_982 P C ec74239_3176_1_431 Bool.true (nat_lit 1697100454781278748671) (ec74239_3176_1_1127 P C)

theorem ec74239_3176_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_625 P) (Nat.add ec74239_3176_1_190 ec74239_3176_1_251) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_3176_1_625 P) ec74239_3176_1_128 ec74239_3176_1_374 ec74239_3176_1_190 ec74239_3176_1_251 (ec74239_3176_1_631 P ec74239_3176_1_83 ec74239_3176_1_150 (nat_lit 3519) (ec74239_3176_1_623 P (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec74239_3176_1_917 P))) (ec74239_3176_1_634 P ec74239_3176_1_366 ec74239_3176_1_220 (nat_lit 256) (ec74239_3176_1_626 P ec74239_3176_1_0 ec74239_3176_1_366 ec74239_3176_1_216 (ec74239_3176_1_838 P))) ec74239_3176_1_1125

theorem ec74239_3176_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_625 P) ec74239_3176_1_369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_625 P) (Nat.add ec74239_3176_1_352 ec74239_3176_1_369) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_3176_1_625 P) ec74239_3176_1_352 ec74239_3176_1_369 Bool.true Bool.false (ec74239_3176_1_1132 P)

theorem ec74239_3176_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) ec74239_3176_1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_450 ec74239_3176_1_686) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_450 ec74239_3176_1_686 Bool.true Bool.false (ec74239_3176_1_1131 P C)

theorem ec74239_3176_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_419 P) (ec74239_3176_1_395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_595 ec74239_3176_1_424) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_981 P C (ec74239_3176_1_419 P) (ec74239_3176_1_395 P) ec74239_3176_1_595 ec74239_3176_1_424 (ec74239_3176_1_977 P C ec74239_3176_1_356 (ec74239_3176_1_419 P) (ec74239_3176_1_958 P C) (ec74239_3176_1_1028 P C)) (ec74239_3176_1_1108 P C)

theorem ec74239_3176_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_595 ec74239_3176_1_424) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1136 P C (ec74239_3176_1_404 P)

theorem ec74239_3176_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_308 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_628) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_628 (ec74239_3176_1_308 P) (ec74239_3176_1_1036 P C) (ec74239_3176_1_1103 P C)

theorem ec74239_3176_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_308 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_628) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_628 (ec74239_3176_1_308 P) (ec74239_3176_1_1036 P C) (ec74239_3176_1_1103 P C)

theorem ec74239_3176_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_628 (ec74239_3176_1_1036 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_628 (ec74239_3176_1_308 P) (ec74239_3176_1_1036 P C) (ec74239_3176_1_1103 P C)

theorem ec74239_3176_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_294 P) (ec74239_3176_1_132 P C))) (Nat.add ec74239_3176_1_512 ec74239_3176_1_523) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_983 P C (ec74239_3176_1_294 P) (ec74239_3176_1_132 P C) ec74239_3176_1_512 ec74239_3176_1_523 (ec74239_3176_1_977 P C ec74239_3176_1_263 (ec74239_3176_1_294 P) (ec74239_3176_1_815 P C) (ec74239_3176_1_1076 P C)) (ec74239_3176_1_977 P C ec74239_3176_1_281 (ec74239_3176_1_132 P C) (ec74239_3176_1_844 P C) (ec74239_3176_1_1073 P C))

theorem ec74239_3176_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) ec74239_3176_1_727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_707 ec74239_3176_1_727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_707 ec74239_3176_1_727 Bool.false Bool.false (ec74239_3176_1_1137 P C)

theorem ec74239_3176_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_975 P C) (ec74239_3176_1_385 P C) ec74239_3176_1_499 → @Eq.{1} Real (ec74239_3176_1_385 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_294 P) (ec74239_3176_1_132 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_719 ec74239_3176_1_499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_986 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_294 P) (ec74239_3176_1_132 P C)) (ec74239_3176_1_385 P C) ec74239_3176_1_719 ec74239_3176_1_499 (ec74239_3176_1_1141 P C)

theorem ec74239_3176_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_294 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_159 P) (ec74239_3176_1_40 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_750 ec74239_3176_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_986 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_159 P) (ec74239_3176_1_40 P)) (ec74239_3176_1_294 P) ec74239_3176_1_750 ec74239_3176_1_510 (ec74239_3176_1_983 P C (ec74239_3176_1_159 P) (ec74239_3176_1_40 P) ec74239_3176_1_552 ec74239_3176_1_576 (ec74239_3176_1_977 P C ec74239_3176_1_334 (ec74239_3176_1_159 P) (ec74239_3176_1_942 P C) (ec74239_3176_1_1064 P C)) (ec74239_3176_1_977 P C ec74239_3176_1_344 (ec74239_3176_1_40 P) (ec74239_3176_1_951 P C) (ec74239_3176_1_1059 P C))) (ec74239_3176_1_978 P C ec74239_3176_1_263 (ec74239_3176_1_294 P) (ec74239_3176_1_815 P C) (ec74239_3176_1_1076 P C))

theorem ec74239_3176_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_750 ec74239_3176_1_510) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1147 P C ((ec74239_3176_1_212 P).2.2.2.2.2.2.2.2.2.2.1 (ec74239_3176_1_680 P))

theorem ec74239_3176_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec74239_3176_1_110 P C) (ec74239_3176_1_559 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_446 ec74239_3176_1_531) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1113 P C (ec74239_3176_1_978 P C ec74239_3176_1_298 (ec74239_3176_1_559 P C) (ec74239_3176_1_857 P C) (ec74239_3176_1_1072 P C))

theorem ec74239_3176_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_328 P) ec74239_3176_1_776 → @Eq.{1} Real (ec74239_3176_1_328 P) (ec74239_3176_1_308 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_794 ec74239_3176_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (ec74239_3176_1_308 P) (ec74239_3176_1_328 P) ec74239_3176_1_794 ec74239_3176_1_776 (ec74239_3176_1_1139 P C)

theorem ec74239_3176_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) ec74239_3176_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_811 ec74239_3176_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_811 ec74239_3176_1_821 Bool.false Bool.false (ec74239_3176_1_1148 P C)

theorem ec74239_3176_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_471 ec74239_3176_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1093 P C (ec74239_3176_1_1079 P C)

theorem ec74239_3176_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_471 ec74239_3176_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1154 P C (ec74239_3176_1_35 P)

theorem ec74239_3176_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_324 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_620) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_620 (ec74239_3176_1_324 P) (ec74239_3176_1_1035 P C) (ec74239_3176_1_1140 P C)

theorem ec74239_3176_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_620 (ec74239_3176_1_1035 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_620 (ec74239_3176_1_324 P) (ec74239_3176_1_1035 P C) (ec74239_3176_1_1140 P C)

theorem ec74239_3176_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_324 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_620) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_620 (ec74239_3176_1_324 P) (ec74239_3176_1_1035 P C) (ec74239_3176_1_1140 P C)

theorem ec74239_3176_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_385 P C) (ec74239_3176_1_110 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_506 ec74239_3176_1_444) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_985 P C (ec74239_3176_1_385 P C) (ec74239_3176_1_110 P C) ec74239_3176_1_506 ec74239_3176_1_444 (ec74239_3176_1_977 P C ec74239_3176_1_254 (ec74239_3176_1_385 P C) (ec74239_3176_1_761 P C) (ec74239_3176_1_1077 P C)) (ec74239_3176_1_1101 P C)

theorem ec74239_3176_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.mul (Nat.succ (nat_lit 91)) ec74239_3176_1_681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_982 P C ec74239_3176_1_681 Bool.false (nat_lit 91) (ec74239_3176_1_1155 P C)

theorem ec74239_3176_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_559 P C) (ec74239_3176_1_535 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_532 ec74239_3176_1_730) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_981 P C (ec74239_3176_1_559 P C) (ec74239_3176_1_535 P C) ec74239_3176_1_532 ec74239_3176_1_730 (ec74239_3176_1_977 P C ec74239_3176_1_298 (ec74239_3176_1_559 P C) (ec74239_3176_1_857 P C) (ec74239_3176_1_1072 P C)) (ec74239_3176_1_1121 P C)

theorem ec74239_3176_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_423 ec74239_3176_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1117 P C (ec74239_3176_1_1084 P C)

theorem ec74239_3176_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_324 P))) ec74239_3176_1_791 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1054 P C (ec74239_3176_1_324 P) ec74239_3176_1_791 (ec74239_3176_1_1157 P C)

theorem ec74239_3176_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_423 ec74239_3176_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1171 P C (ec74239_3176_1_694 P)

theorem ec74239_3176_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6788401819125114995984) ec74239_3176_1_386 (Nat.add (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) (Nat.mul (Nat.succ n) (Nat.add (ec74239_3176_1_400 ec74239_3176_1_102) (Nat.mul (nat_lit 128) ec74239_3176_1_478))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1114 P C (ec74239_3176_1_1090 P C)

theorem ec74239_3176_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 6788401819125114995984) ec74239_3176_1_386 (Nat.add (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (ec74239_3176_1_400 ec74239_3176_1_102) (Nat.mul (nat_lit 128) ec74239_3176_1_478))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1174 P C (nat_lit 0)

theorem ec74239_3176_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1175 P C (@Eq.refl.{1} Bool Bool.true)

theorem ec74239_3176_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6788401819125114995984) ec74239_3176_1_386 (ec74239_3176_1_970 P C)) (Nat.add ec74239_3176_1_969 ec74239_3176_1_1000) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec74239_3176_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1176 P C Bool.true

theorem ec74239_3176_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_3176_1_61 P)) ec74239_3176_1_717 → @Eq.{1} Real (ec74239_3176_1_324 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_3176_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_792 ec74239_3176_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_324 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_3176_1_61 P)) ec74239_3176_1_792 ec74239_3176_1_717 (ec74239_3176_1_1159 P C)

theorem ec74239_3176_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) ec74239_3176_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_668 ec74239_3176_1_936) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_668 ec74239_3176_1_936 Bool.false Bool.false (ec74239_3176_1_1173 P C)

theorem ec74239_3176_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT ec74239_3176_1_122 (ec74239_3176_1_309 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_428 ec74239_3176_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1129 P C (ec74239_3176_1_1087 P C)

theorem ec74239_3176_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_395 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_610 (ec74239_3176_1_395 P) (ec74239_3176_1_1033 P C) (ec74239_3176_1_1158 P C)

theorem ec74239_3176_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_610 (ec74239_3176_1_1033 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_610 (ec74239_3176_1_395 P) (ec74239_3176_1_1033 P C) (ec74239_3176_1_1158 P C)

theorem ec74239_3176_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_610 (ec74239_3176_1_395 P) (ec74239_3176_1_1033 P C) (ec74239_3176_1_1158 P C)

theorem ec74239_3176_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_343 P) ec74239_3176_1_774 → @Eq.{1} Real (ec74239_3176_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_324 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_791 ec74239_3176_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_324 P)) (ec74239_3176_1_343 P) ec74239_3176_1_791 ec74239_3176_1_774 (ec74239_3176_1_1172 P C)

theorem ec74239_3176_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_385 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_294 P) (ec74239_3176_1_132 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_719 ec74239_3176_1_499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1144 P C (ec74239_3176_1_978 P C ec74239_3176_1_254 (ec74239_3176_1_385 P C) (ec74239_3176_1_761 P C) (ec74239_3176_1_1077 P C))

theorem ec74239_3176_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_63 P) ec74239_3176_1_688 → @Eq.{1} Real (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_788 ec74239_3176_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) ec74239_3176_1_788 ec74239_3176_1_688 (ec74239_3176_1_1184 P C)

theorem ec74239_3176_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_601 ec74239_3176_1_45 (ec74239_3176_1_1031 P C) (ec74239_3176_1_1185 P C)

theorem ec74239_3176_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_601 (ec74239_3176_1_1031 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_601 ec74239_3176_1_45 (ec74239_3176_1_1031 P C) (ec74239_3176_1_1185 P C)

theorem ec74239_3176_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_707 ec74239_3176_1_727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1143 P C (ec74239_3176_1_1124 P C)

theorem ec74239_3176_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec74239_3176_1_44) ec74239_3176_1_800 → @Eq.{1} Real ec74239_3176_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec74239_3176_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_784 ec74239_3176_1_800) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C ec74239_3176_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec74239_3176_1_44) ec74239_3176_1_784 ec74239_3176_1_800 (ec74239_3176_1_1194 P C)

theorem ec74239_3176_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_811 ec74239_3176_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1153 P C (ec74239_3176_1_1128 P C)

theorem ec74239_3176_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_140 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_592 (ec74239_3176_1_140 P) (ec74239_3176_1_1029 P C) (ec74239_3176_1_1195 P C)

theorem ec74239_3176_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_140 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_592 (ec74239_3176_1_140 P) (ec74239_3176_1_1029 P C) (ec74239_3176_1_1195 P C)

theorem ec74239_3176_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_592 (ec74239_3176_1_1029 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_592 (ec74239_3176_1_140 P) (ec74239_3176_1_1029 P C) (ec74239_3176_1_1195 P C)

theorem ec74239_3176_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_313 P) ec74239_3176_1_758 → @Eq.{1} Real (ec74239_3176_1_313 P) (ec74239_3176_1_140 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_782 ec74239_3176_1_758) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (ec74239_3176_1_140 P) (ec74239_3176_1_313 P) ec74239_3176_1_782 ec74239_3176_1_758 (ec74239_3176_1_1203 P C)

theorem ec74239_3176_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_450 ec74239_3176_1_686) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1135 P C (ec74239_3176_1_1162 P C)

theorem ec74239_3176_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_285 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_582) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_582 (ec74239_3176_1_285 P C) (ec74239_3176_1_1027 P C) (ec74239_3176_1_1204 P C)

theorem ec74239_3176_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_285 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_582) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_582 (ec74239_3176_1_285 P C) (ec74239_3176_1_1027 P C) (ec74239_3176_1_1204 P C)

theorem ec74239_3176_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_582 (ec74239_3176_1_1027 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_582 (ec74239_3176_1_285 P C) (ec74239_3176_1_1027 P C) (ec74239_3176_1_1204 P C)

theorem ec74239_3176_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_757 ec74239_3176_1_843) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_757 ec74239_3176_1_843 Bool.false Bool.false (ec74239_3176_1_986 P C (ec74239_3176_1_73 P) (ec74239_3176_1_159 P) ec74239_3176_1_605 ec74239_3176_1_555 (ec74239_3176_1_977 P C ec74239_3176_1_378 (ec74239_3176_1_73 P) (ec74239_3176_1_963 P C) (ec74239_3176_1_974 P C)) (ec74239_3176_1_978 P C ec74239_3176_1_334 (ec74239_3176_1_159 P) (ec74239_3176_1_942 P C) (ec74239_3176_1_1064 P C)) (ec74239_3176_1_101 P).2) (ec74239_3176_1_1197 P C)

theorem ec74239_3176_1_1213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_3176_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec74239_3176_1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_784 ec74239_3176_1_800) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1199 P C (ec74239_3176_1_1047 P C ec74239_3176_1_44 ec74239_3176_1_799 (nat_lit 3) (ec74239_3176_1_1075 P C))

theorem ec74239_3176_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_784 ec74239_3176_1_800) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1213 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec74239_3176_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_548 (ec74239_3176_1_1025 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_548 (ec74239_3176_1_328 P) (ec74239_3176_1_1025 P C) (ec74239_3176_1_1211 P C)

theorem ec74239_3176_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_328 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_548 (ec74239_3176_1_328 P) (ec74239_3176_1_1025 P C) (ec74239_3176_1_1211 P C)

theorem ec74239_3176_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_328 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_548 (ec74239_3176_1_328 P) (ec74239_3176_1_1025 P C) (ec74239_3176_1_1211 P C)

theorem ec74239_3176_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_915) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_915 Bool.false (nat_lit 1599) (ec74239_3176_1_1214 P C)

theorem ec74239_3176_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_285 P C)) ec74239_3176_1_780 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C))) (Nat.add ec74239_3176_1_777 ec74239_3176_1_780) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C) ec74239_3176_1_777 ec74239_3176_1_780 (ec74239_3176_1_1217 P C)

theorem ec74239_3176_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_538 (ec74239_3176_1_1023 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_538 (ec74239_3176_1_343 P) (ec74239_3176_1_1023 P C) (ec74239_3176_1_1215 P C)

theorem ec74239_3176_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_343 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_538) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_538 (ec74239_3176_1_343 P) (ec74239_3176_1_1023 P C) (ec74239_3176_1_1215 P C)

theorem ec74239_3176_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_538) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_538 (ec74239_3176_1_343 P) (ec74239_3176_1_1023 P C) (ec74239_3176_1_1215 P C)

theorem ec74239_3176_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_530) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_530 (ec74239_3176_1_40 P) (ec74239_3176_1_1022 P C) (ec74239_3176_1_1220 P C)

theorem ec74239_3176_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_530) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_530 (ec74239_3176_1_40 P) (ec74239_3176_1_1022 P C) (ec74239_3176_1_1220 P C)

theorem ec74239_3176_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_530 (ec74239_3176_1_1022 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_530 (ec74239_3176_1_40 P) (ec74239_3176_1_1022 P C) (ec74239_3176_1_1220 P C)

theorem ec74239_3176_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_524 (ec74239_3176_1_1015 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_524 (ec74239_3176_1_419 P) (ec74239_3176_1_1015 P C) (ec74239_3176_1_1227 P C)

theorem ec74239_3176_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_419 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_524 (ec74239_3176_1_419 P) (ec74239_3176_1_1015 P C) (ec74239_3176_1_1227 P C)

theorem ec74239_3176_1_1230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_419 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_524 (ec74239_3176_1_419 P) (ec74239_3176_1_1015 P C) (ec74239_3176_1_1227 P C)

theorem ec74239_3176_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_40 P) ec74239_3176_1_771 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_419 P) (ec74239_3176_1_40 P)) (Nat.add ec74239_3176_1_769 ec74239_3176_1_771) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1048 P C (ec74239_3176_1_419 P) (ec74239_3176_1_40 P) ec74239_3176_1_769 ec74239_3176_1_771 (ec74239_3176_1_1230 P C)

theorem ec74239_3176_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_395 P) ec74239_3176_1_789 → @Eq.{1} Real (ec74239_3176_1_419 P) (ec74239_3176_1_395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_768 ec74239_3176_1_789) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_419 P) (ec74239_3176_1_395 P) ec74239_3176_1_768 ec74239_3176_1_789 (ec74239_3176_1_1229 P C)

theorem ec74239_3176_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_511 (ec74239_3176_1_1011 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_511 (ec74239_3176_1_416 P) (ec74239_3176_1_1011 P C) (ec74239_3176_1_1228 P C)

theorem ec74239_3176_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_511) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_511 (ec74239_3176_1_416 P) (ec74239_3176_1_1011 P C) (ec74239_3176_1_1228 P C)

theorem ec74239_3176_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_668 ec74239_3176_1_936) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1182 P C (ec74239_3176_1_1201 P C)

theorem ec74239_3176_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) ec74239_3176_1_960 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add ec74239_3176_1_954 ec74239_3176_1_960) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C ec74239_3176_1_954 ec74239_3176_1_960 Bool.false Bool.true (ec74239_3176_1_1236 P C)

theorem ec74239_3176_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_416 P))) ec74239_3176_1_765 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1054 P C (ec74239_3176_1_416 P) ec74239_3176_1_765 (ec74239_3176_1_1235 P C)

theorem ec74239_3176_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_328 P) (ec74239_3176_1_308 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_794 ec74239_3176_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1152 P C (ec74239_3176_1_1216 P C)

theorem ec74239_3176_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_794 ec74239_3176_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1242 P C (ec74239_3176_1_312 P).2

theorem ec74239_3176_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_504 (ec74239_3176_1_1010 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_504 (ec74239_3176_1_503 P C) (ec74239_3176_1_1010 P C) (ec74239_3176_1_1234 P C)

theorem ec74239_3176_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_503 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_504 (ec74239_3176_1_503 P C) (ec74239_3176_1_1010 P C) (ec74239_3176_1_1234 P C)

theorem ec74239_3176_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_503 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_504 (ec74239_3176_1_503 P C) (ec74239_3176_1_1010 P C) (ec74239_3176_1_1234 P C)

theorem ec74239_3176_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_441 P) ec74239_3176_1_744 → @Eq.{1} Real (ec74239_3176_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_416 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_765 ec74239_3176_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_416 P)) (ec74239_3176_1_441 P) ec74239_3176_1_765 ec74239_3176_1_744 (ec74239_3176_1_1240 P C)

theorem ec74239_3176_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_897) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_897 Bool.false (nat_lit 1599) (ec74239_3176_1_1243 P C)

theorem ec74239_3176_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P))) (Nat.add ec74239_3176_1_796 ec74239_3176_1_770) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1130 P C (ec74239_3176_1_1225 P C)

theorem ec74239_3176_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_479 (ec74239_3176_1_313 P) (ec74239_3176_1_1008 P C) (ec74239_3176_1_1244 P C)

theorem ec74239_3176_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_479 (ec74239_3176_1_1008 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_479 (ec74239_3176_1_313 P) (ec74239_3176_1_1008 P C) (ec74239_3176_1_1244 P C)

theorem ec74239_3176_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_313 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_479 (ec74239_3176_1_313 P) (ec74239_3176_1_1008 P C) (ec74239_3176_1_1244 P C)

theorem ec74239_3176_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_900 ec74239_3176_1_916) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_900 ec74239_3176_1_916 Bool.false Bool.false (ec74239_3176_1_1248 P C)

theorem ec74239_3176_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_285 P C) ec74239_3176_1_779 → @Eq.{1} Real (ec74239_3176_1_285 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_894 ec74239_3176_1_779) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P)) (ec74239_3176_1_285 P C) ec74239_3176_1_894 ec74239_3176_1_779 (ec74239_3176_1_1249 P C)

theorem ec74239_3176_1_1255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_503 P C)) ec74239_3176_1_760 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C))) (Nat.add ec74239_3176_1_755 ec74239_3176_1_760) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C) ec74239_3176_1_755 ec74239_3176_1_760 (ec74239_3176_1_1252 P C)

theorem ec74239_3176_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_473 (ec74239_3176_1_1005 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_473 (ec74239_3176_1_121 P) (ec74239_3176_1_1005 P C) (ec74239_3176_1_1251 P C)

theorem ec74239_3176_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_473) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_473 (ec74239_3176_1_121 P) (ec74239_3176_1_1005 P C) (ec74239_3176_1_1251 P C)

theorem ec74239_3176_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_343 P)) ec74239_3176_1_773 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_121 P) (ec74239_3176_1_343 P))) (Nat.add ec74239_3176_1_754 ec74239_3176_1_773) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_121 P) (ec74239_3176_1_343 P) ec74239_3176_1_754 ec74239_3176_1_773 (ec74239_3176_1_1257 P C)

theorem ec74239_3176_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_484 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_455) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_455 (ec74239_3176_1_484 P) (ec74239_3176_1_1003 P C) (ec74239_3176_1_1256 P C)

theorem ec74239_3176_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_484 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_455) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_455 (ec74239_3176_1_484 P) (ec74239_3176_1_1003 P C) (ec74239_3176_1_1256 P C)

theorem ec74239_3176_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_455 (ec74239_3176_1_1003 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_455 (ec74239_3176_1_484 P) (ec74239_3176_1_1003 P C) (ec74239_3176_1_1256 P C)

theorem ec74239_3176_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_343 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_324 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_791 ec74239_3176_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1190 P C (ec74239_3176_1_1222 P C)

theorem ec74239_3176_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_791 ec74239_3176_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1264 P C (ec74239_3176_1_325 P).1

theorem ec74239_3176_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_132 P C) ec74239_3176_1_732 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C)) (Nat.add ec74239_3176_1_751 ec74239_3176_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1048 P C (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C) ec74239_3176_1_751 ec74239_3176_1_732 (ec74239_3176_1_1262 P C)

theorem ec74239_3176_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_458 P) ec74239_3176_1_879 → @Eq.{1} Real (ec74239_3176_1_484 P) (ec74239_3176_1_458 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_752 ec74239_3176_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_484 P) (ec74239_3176_1_458 P) ec74239_3176_1_752 ec74239_3176_1_879 (ec74239_3176_1_1261 P C)

theorem ec74239_3176_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_893) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_893 Bool.false (nat_lit 1599) (ec74239_3176_1_1265 P C)

theorem ec74239_3176_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_559 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_448) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_448 (ec74239_3176_1_559 P C) (ec74239_3176_1_999 P C) (ec74239_3176_1_1263 P C)

theorem ec74239_3176_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_559 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_448) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_448 (ec74239_3176_1_559 P C) (ec74239_3176_1_999 P C) (ec74239_3176_1_1263 P C)

theorem ec74239_3176_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_448 (ec74239_3176_1_999 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_448 (ec74239_3176_1_559 P C) (ec74239_3176_1_999 P C) (ec74239_3176_1_1263 P C)

theorem ec74239_3176_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_896 ec74239_3176_1_865) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_896 ec74239_3176_1_865 Bool.false Bool.false (ec74239_3176_1_1268 P C)

theorem ec74239_3176_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_535 P C) ec74239_3176_1_852 → @Eq.{1} Real (ec74239_3176_1_559 P C) (ec74239_3176_1_535 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_747 ec74239_3176_1_852) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1050 P C (ec74239_3176_1_559 P C) (ec74239_3176_1_535 P C) ec74239_3176_1_747 ec74239_3176_1_852 (ec74239_3176_1_1269 P C)

theorem ec74239_3176_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_422) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_422 (ec74239_3176_1_441 P) (ec74239_3176_1_997 P C) (ec74239_3176_1_1271 P C)

theorem ec74239_3176_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_441 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_422) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_422 (ec74239_3176_1_441 P) (ec74239_3176_1_997 P C) (ec74239_3176_1_1271 P C)

theorem ec74239_3176_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_422 (ec74239_3176_1_997 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_422 (ec74239_3176_1_441 P) (ec74239_3176_1_997 P C) (ec74239_3176_1_1271 P C)

theorem ec74239_3176_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_640 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_408 (ec74239_3176_1_640 P C) (ec74239_3176_1_994 P C) (ec74239_3176_1_1276 P C)

theorem ec74239_3176_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_640 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_408 (ec74239_3176_1_640 P C) (ec74239_3176_1_994 P C) (ec74239_3176_1_1276 P C)

theorem ec74239_3176_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_408 (ec74239_3176_1_994 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_408 (ec74239_3176_1_640 P C) (ec74239_3176_1_994 P C) (ec74239_3176_1_1276 P C)

theorem ec74239_3176_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_419 P) (ec74239_3176_1_395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_768 ec74239_3176_1_789) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1232 P C (ec74239_3176_1_1186 P C)

theorem ec74239_3176_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_768 ec74239_3176_1_789) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1280 P C (ec74239_3176_1_404 P)

theorem ec74239_3176_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C))) (Nat.add ec74239_3176_1_777 ec74239_3176_1_780) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1219 P C (ec74239_3176_1_1209 P C)

theorem ec74239_3176_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_441 P)) ec74239_3176_1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P))) (Nat.add ec74239_3176_1_740 ec74239_3176_1_741) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P) ec74239_3176_1_740 ec74239_3176_1_741 (ec74239_3176_1_1278 P C)

theorem ec74239_3176_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_889) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_889 Bool.false (nat_lit 1599) (ec74239_3176_1_1281 P C)

theorem ec74239_3176_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_390 (ec74239_3176_1_971 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_390 (ec74239_3176_1_749 P C) (ec74239_3176_1_971 P C) (ec74239_3176_1_1279 P C)

theorem ec74239_3176_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_749 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_390 (ec74239_3176_1_749 P C) (ec74239_3176_1_971 P C) (ec74239_3176_1_1279 P C)

theorem ec74239_3176_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_749 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_390 (ec74239_3176_1_749 P C) (ec74239_3176_1_971 P C) (ec74239_3176_1_1279 P C)

theorem ec74239_3176_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_503 P C) ec74239_3176_1_762 → @Eq.{1} Real (ec74239_3176_1_503 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_888 ec74239_3176_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C)) (ec74239_3176_1_503 P C) ec74239_3176_1_888 ec74239_3176_1_762 (ec74239_3176_1_1282 P C)

theorem ec74239_3176_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_559 P C) ec74239_3176_1_748 → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_749 P C) (ec74239_3176_1_559 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_736 ec74239_3176_1_748) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1051 P C (ec74239_3176_1_749 P C) (ec74239_3176_1_559 P C) ec74239_3176_1_736 ec74239_3176_1_748 (ec74239_3176_1_1287 P C)

theorem ec74239_3176_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_132 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_377) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_377 (ec74239_3176_1_132 P C) (ec74239_3176_1_964 P C) (ec74239_3176_1_1285 P C)

theorem ec74239_3176_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_377 (ec74239_3176_1_964 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_377 (ec74239_3176_1_132 P C) (ec74239_3176_1_964 P C) (ec74239_3176_1_1285 P C)

theorem ec74239_3176_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_132 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_377) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_377 (ec74239_3176_1_132 P C) (ec74239_3176_1_964 P C) (ec74239_3176_1_1285 P C)

theorem ec74239_3176_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_528 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_365 (ec74239_3176_1_528 P) (ec74239_3176_1_955 P C) (ec74239_3176_1_1291 P C)

theorem ec74239_3176_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_528 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_365 (ec74239_3176_1_528 P) (ec74239_3176_1_955 P C) (ec74239_3176_1_1291 P C)

theorem ec74239_3176_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_365 (ec74239_3176_1_955 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_365 (ec74239_3176_1_528 P) (ec74239_3176_1_955 P C) (ec74239_3176_1_1291 P C)

theorem ec74239_3176_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_132 P C)) ec74239_3176_1_731 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C))) (Nat.add ec74239_3176_1_726 ec74239_3176_1_731) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1053 P C (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C) ec74239_3176_1_726 ec74239_3176_1_731 (ec74239_3176_1_1293 P C)

theorem ec74239_3176_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_614 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_342 (ec74239_3176_1_614 P C) (ec74239_3176_1_932 P) (ec74239_3176_1_1295 P C)

theorem ec74239_3176_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_614 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_342 (ec74239_3176_1_614 P C) (ec74239_3176_1_932 P) (ec74239_3176_1_1295 P C)

theorem ec74239_3176_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_342 (ec74239_3176_1_932 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_342 (ec74239_3176_1_614 P C) (ec74239_3176_1_932 P) (ec74239_3176_1_1295 P C)

theorem ec74239_3176_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_142 P C) ec74239_3176_1_795 → @LE.le.{0} Real Real.instLE (ec74239_3176_1_614 P C) (ec74239_3176_1_142 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_725 ec74239_3176_1_795) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1056 P C (ec74239_3176_1_614 P C) (ec74239_3176_1_142 P C) ec74239_3176_1_725 ec74239_3176_1_795 (ec74239_3176_1_1297 P C)

theorem ec74239_3176_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_333 ec74239_3176_1_43 (ec74239_3176_1_919 P) (ec74239_3176_1_1299 P C)

theorem ec74239_3176_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_333 ec74239_3176_1_43 (ec74239_3176_1_919 P) (ec74239_3176_1_1299 P C)

theorem ec74239_3176_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_333 (ec74239_3176_1_919 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_333 ec74239_3176_1_43 (ec74239_3176_1_919 P) (ec74239_3176_1_1299 P C)

theorem ec74239_3176_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec74239_3176_1_43) (Nat.mul (nat_lit 256) ec74239_3176_1_718) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1047 P C ec74239_3176_1_43 ec74239_3176_1_718 (nat_lit 256) (ec74239_3176_1_1302 P C)

theorem ec74239_3176_1_1305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec74239_3176_1_43)) (Nat.mul (nat_lit 6) ec74239_3176_1_721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C ec74239_3176_1_43 ec74239_3176_1_721 (nat_lit 6) (ec74239_3176_1_1301 P C)

theorem ec74239_3176_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_61 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_316 (ec74239_3176_1_61 P) (ec74239_3176_1_899 P) (ec74239_3176_1_1303 P C)

theorem ec74239_3176_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_316 (ec74239_3176_1_899 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_316 (ec74239_3176_1_61 P) (ec74239_3176_1_899 P) (ec74239_3176_1_1303 P C)

theorem ec74239_3176_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_316 (ec74239_3176_1_61 P) (ec74239_3176_1_899 P) (ec74239_3176_1_1303 P C)

theorem ec74239_3176_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_313 P) (ec74239_3176_1_140 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_782 ec74239_3176_1_758) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1207 P C (ec74239_3176_1_1250 P C)

theorem ec74239_3176_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_782 ec74239_3176_1_758) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1310 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec74239_3176_1_304 P) (ec74239_3176_1_80 P) (ec74239_3176_1_507 P))

theorem ec74239_3176_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_36 ec74239_3176_1_696 → @Eq.{1} Real ec74239_3176_1_36 ec74239_3176_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_722 ec74239_3176_1_696) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C ec74239_3176_1_77 ec74239_3176_1_36 ec74239_3176_1_722 ec74239_3176_1_696 (ec74239_3176_1_1305 P C)

theorem ec74239_3176_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_61 P))) ec74239_3176_1_709 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1054 P C (ec74239_3176_1_61 P) ec74239_3176_1_709 (ec74239_3176_1_1308 P C)

theorem ec74239_3176_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_3176_1_61 P)) (Nat.mul (nat_lit 3) ec74239_3176_1_709) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1047 P C (ec74239_3176_1_61 P) ec74239_3176_1_709 (nat_lit 3) (ec74239_3176_1_1308 P C)

theorem ec74239_3176_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec74239_3176_1_61 P))) (Nat.mul (nat_lit 300) ec74239_3176_1_713) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C (ec74239_3176_1_61 P) ec74239_3176_1_713 (nat_lit 300) (ec74239_3176_1_1306 P C)

theorem ec74239_3176_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_303 (ec74239_3176_1_862 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_303 (ec74239_3176_1_322 P) (ec74239_3176_1_862 P) (ec74239_3176_1_1307 P C)

theorem ec74239_3176_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_322 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_303 (ec74239_3176_1_322 P) (ec74239_3176_1_862 P) (ec74239_3176_1_1307 P C)

theorem ec74239_3176_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_880) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_880 Bool.false (nat_lit 1599) (ec74239_3176_1_1311 P C)

theorem ec74239_3176_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_322 P) ec74239_3176_1_699 → @Eq.{1} Real (ec74239_3176_1_322 P) (ec74239_3176_1_109 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_716 ec74239_3176_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (ec74239_3176_1_109 P) (ec74239_3176_1_322 P) ec74239_3176_1_716 ec74239_3176_1_699 (ec74239_3176_1_1315 P C)

theorem ec74239_3176_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_140 P) ec74239_3176_1_781 → @Eq.{1} Real (ec74239_3176_1_140 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_709 ec74239_3176_1_781) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_61 P)) (ec74239_3176_1_140 P) ec74239_3176_1_709 ec74239_3176_1_781 (ec74239_3176_1_1313 P C)

theorem ec74239_3176_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_288) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_288 ec74239_3176_1_36 (ec74239_3176_1_848 P) (ec74239_3176_1_1316 P C)

theorem ec74239_3176_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_288 (ec74239_3176_1_848 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_288 ec74239_3176_1_36 (ec74239_3176_1_848 P) (ec74239_3176_1_1316 P C)

theorem ec74239_3176_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_285 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_142 P C) (ec74239_3176_1_40 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_894 ec74239_3176_1_779) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1254 P C (ec74239_3176_1_1210 P C)

theorem ec74239_3176_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_419 P) (ec74239_3176_1_40 P)) (Nat.add ec74239_3176_1_769 ec74239_3176_1_771) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1231 P C (ec74239_3176_1_1226 P C)

theorem ec74239_3176_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_268 (ec74239_3176_1_837 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_268 ec74239_3176_1_39 (ec74239_3176_1_837 P) (ec74239_3176_1_1325 P C)

theorem ec74239_3176_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_892 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_886 ec74239_3176_1_892) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_886 ec74239_3176_1_892 Bool.false Bool.false (ec74239_3176_1_1319 P C)

theorem ec74239_3176_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_614 P C) (ec74239_3176_1_142 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_725 ec74239_3176_1_795) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1300 P C (ec74239_3176_1_1105 P C)

theorem ec74239_3176_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_246 (ec74239_3176_1_819 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_819 P) (ec74239_3176_1_1331 P C)

theorem ec74239_3176_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_819 P) (ec74239_3176_1_1331 P C)

theorem ec74239_3176_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec74239_3176_1_819 P) (ec74239_3176_1_1331 P C)

theorem ec74239_3176_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_900 ec74239_3176_1_916) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1253 P C (ec74239_3176_1_1218 P C)

theorem ec74239_3176_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 220) ec74239_3176_1_685) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_685 (nat_lit 220) (ec74239_3176_1_1335 P C)

theorem ec74239_3176_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 210) ec74239_3176_1_684) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1047 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_684 (nat_lit 210) (ec74239_3176_1_1336 P C)

theorem ec74239_3176_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_188 (ec74239_3176_1_787 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_188 (ec74239_3176_1_309 P) (ec74239_3176_1_787 P) (ec74239_3176_1_1334 P C)

theorem ec74239_3176_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_309 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_188 (ec74239_3176_1_309 P) (ec74239_3176_1_787 P) (ec74239_3176_1_1334 P C)

theorem ec74239_3176_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_38 P))) ec74239_3176_1_693 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1054 P C (ec74239_3176_1_38 P) ec74239_3176_1_693 (ec74239_3176_1_1340 P C)

theorem ec74239_3176_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_173 (ec74239_3176_1_759 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_173 (ec74239_3176_1_97 P) (ec74239_3176_1_759 P) (ec74239_3176_1_1342 P C)

theorem ec74239_3176_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_684 → @LE.le.{0} Real Real.instLE (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_682 ec74239_3176_1_684) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1056 P C (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec74239_3176_1_682 ec74239_3176_1_684 (ec74239_3176_1_1343 P C)

theorem ec74239_3176_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_121 P) (ec74239_3176_1_343 P))) (Nat.add ec74239_3176_1_754 ec74239_3176_1_773) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1260 P C (ec74239_3176_1_1221 P C)

theorem ec74239_3176_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_111 (ec74239_3176_1_672 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_111 ec74239_3176_1_366 (ec74239_3176_1_672 P) (ec74239_3176_1_1347 P C)

theorem ec74239_3176_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_308 P) ec74239_3176_1_793 → @Eq.{1} Real (ec74239_3176_1_308 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_38 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_693 ec74239_3176_1_793) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_38 P)) (ec74239_3176_1_308 P) ec74239_3176_1_693 ec74239_3176_1_793 (ec74239_3176_1_1344 P C)

theorem ec74239_3176_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_46 (ec74239_3176_1_541 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_46 ec74239_3176_1_317 (ec74239_3176_1_541 P) (ec74239_3176_1_1354 P C)

theorem ec74239_3176_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_46 ec74239_3176_1_317 (ec74239_3176_1_541 P) (ec74239_3176_1_1354 P C)

theorem ec74239_3176_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_46 ec74239_3176_1_317 (ec74239_3176_1_541 P) (ec74239_3176_1_1354 P C)

theorem ec74239_3176_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_451 P) ec74239_3176_1_657 → @Eq.{1} Real (ec74239_3176_1_451 P) (ec74239_3176_1_161 P (ec74239_3176_1_343 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_875 ec74239_3176_1_657) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (ec74239_3176_1_161 P (ec74239_3176_1_343 P)) (ec74239_3176_1_451 P) ec74239_3176_1_875 ec74239_3176_1_657 (ec74239_3176_1_1351 P C)

theorem ec74239_3176_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (ec74239_3176_1_451 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 ec74239_3176_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C ec74239_3176_1_12 (ec74239_3176_1_451 P) ec74239_3176_1_218 (ec74239_3176_1_1358 P C)

theorem ec74239_3176_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_451 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 ec74239_3176_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C ec74239_3176_1_12 (ec74239_3176_1_451 P) ec74239_3176_1_218 (ec74239_3176_1_1358 P C)

theorem ec74239_3176_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C) ec74239_3176_1_12 ec74239_3176_1_218 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1044 P C ec74239_3176_1_12 (ec74239_3176_1_451 P) ec74239_3176_1_218 (ec74239_3176_1_1358 P C)

theorem ec74239_3176_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec74239_3176_1_317) (Nat.mul (nat_lit 100) ec74239_3176_1_663) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1047 P C ec74239_3176_1_317 ec74239_3176_1_663 (nat_lit 100) (ec74239_3176_1_1360 P C)

theorem ec74239_3176_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_44 ec74239_3176_1_799 → @Eq.{1} Real ec74239_3176_1_44 ec74239_3176_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_662 ec74239_3176_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C ec74239_3176_1_317 ec74239_3176_1_44 ec74239_3176_1_662 ec74239_3176_1_799 (ec74239_3176_1_1359 P C)

theorem ec74239_3176_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec74239_3176_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_3176_1_647 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1042 P C (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63759253825652)) (ec74239_3176_1_1365 P C)

theorem ec74239_3176_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 63759253825652) ec74239_3176_1_647 (ec74239_3176_1_1041 P C)) ec74239_3176_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_3176_1_647 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1046 P C (nat_lit 1) ec74239_3176_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 63759253825652)) (ec74239_3176_1_1365 P C)

theorem ec74239_3176_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_528 P) ec74239_3176_1_728 → @Eq.{1} Real (ec74239_3176_1_528 P) (ec74239_3176_1_451 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_659 ec74239_3176_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (ec74239_3176_1_451 P) (ec74239_3176_1_528 P) ec74239_3176_1_659 ec74239_3176_1_728 (ec74239_3176_1_1364 P C)

theorem ec74239_3176_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_324 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec74239_3176_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_792 ec74239_3176_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1178 P C (ec74239_3176_1_1314 P C)

theorem ec74239_3176_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_792 ec74239_3176_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1373 P C (ec74239_3176_1_258 P).2.1

theorem ec74239_3176_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec74239_3176_1_83)) (Nat.mul (nat_lit 69) ec74239_3176_1_654) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1052 P C ec74239_3176_1_83 ec74239_3176_1_654 (nat_lit 69) (ec74239_3176_1_1369 P C)

theorem ec74239_3176_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_871) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_871 Bool.false (nat_lit 1599) (ec74239_3176_1_1374 P C)

theorem ec74239_3176_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C))) (Nat.add ec74239_3176_1_755 ec74239_3176_1_760) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1255 P C (ec74239_3176_1_1245 P C)

theorem ec74239_3176_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add (nat_lit 0) ec74239_3176_1_652) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1051 P C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_3176_1_83 (nat_lit 0) ec74239_3176_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_3176_1_1043 P C)) (ec74239_3176_1_1370 P C)

theorem ec74239_3176_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add (nat_lit 0) ec74239_3176_1_652) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1379 P C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec74239_3176_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_3176_1_44 ec74239_3176_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_662 ec74239_3176_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1368 P C (ec74239_3176_1_1075 P C)

theorem ec74239_3176_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_662 ec74239_3176_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1381 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec74239_3176_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) ec74239_3176_1_331 ec74239_3176_1_669 → @LT.lt.{0} Real Real.instLT ec74239_3176_1_129 ec74239_3176_1_331 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_661 ec74239_3176_1_669) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1051 P C ec74239_3176_1_129 ec74239_3176_1_331 ec74239_3176_1_661 ec74239_3176_1_669 (ec74239_3176_1_1376 P C)

theorem ec74239_3176_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_640 P C) ec74239_3176_1_739 → @Eq.{1} Real (ec74239_3176_1_640 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_870 ec74239_3176_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C)) (ec74239_3176_1_640 P C) ec74239_3176_1_870 ec74239_3176_1_739 (ec74239_3176_1_1378 P C)

theorem ec74239_3176_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 4307369892712)) ec74239_3176_1_660) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_660 Bool.true (nat_lit 4307369892712) (ec74239_3176_1_1380 P C)

theorem ec74239_3176_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1887436756799)) ec74239_3176_1_855) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_855 Bool.false (nat_lit 1887436756799) (ec74239_3176_1_1382 P C)

theorem ec74239_3176_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_308 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_38 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_693 ec74239_3176_1_793) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1355 P C (ec74239_3176_1_1138 P C)

theorem ec74239_3176_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_693 ec74239_3176_1_793) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1387 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_3176_1_308 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 210) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec74239_3176_1_186 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 210) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec74239_3176_1_130 Bool.false (nat_lit 210) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 210)))))

theorem ec74239_3176_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_859 ec74239_3176_1_833) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_859 ec74239_3176_1_833 Bool.false Bool.false (ec74239_3176_1_1386 P C)

theorem ec74239_3176_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_863) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_863 Bool.false (nat_lit 1599) (ec74239_3176_1_1388 P C)

theorem ec74239_3176_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_140 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_709 ec74239_3176_1_781) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1321 P C (ec74239_3176_1_1202 P C)

theorem ec74239_3176_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_709 ec74239_3176_1_781) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1391 P C (ec74239_3176_1_69 P).1

theorem ec74239_3176_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_952 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_866 ec74239_3176_1_952) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_866 ec74239_3176_1_952 Bool.false Bool.false (ec74239_3176_1_1390 P C)

theorem ec74239_3176_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_395 P) (ec74239_3176_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_788 ec74239_3176_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1193 P C (ec74239_3176_1_1339 P C)

theorem ec74239_3176_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_788 ec74239_3176_1_688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1394 P C (ec74239_3176_1_694 P)

theorem ec74239_3176_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_860) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_860 Bool.false (nat_lit 1599) (ec74239_3176_1_1392 P C)

theorem ec74239_3176_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec74239_3176_1_416 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_765 ec74239_3176_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1247 P C (ec74239_3176_1_1274 P C)

theorem ec74239_3176_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_765 ec74239_3176_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1397 P C (ec74239_3176_1_417 P).1

theorem ec74239_3176_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_858 Bool.false (nat_lit 1599) (ec74239_3176_1_1395 P C)

theorem ec74239_3176_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_864) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_864 Bool.false (nat_lit 1599) (ec74239_3176_1_1398 P C)

theorem ec74239_3176_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_874 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_861 ec74239_3176_1_874) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_861 ec74239_3176_1_874 Bool.false Bool.false (ec74239_3176_1_1399 P C)

theorem ec74239_3176_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_503 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_328 P) (ec74239_3176_1_285 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_888 ec74239_3176_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1288 P C (ec74239_3176_1_1246 P C)

theorem ec74239_3176_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_484 P) (ec74239_3176_1_132 P C)) (Nat.add ec74239_3176_1_751 ec74239_3176_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1266 P C (ec74239_3176_1_1290 P C)

theorem ec74239_3176_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (ec74239_3176_1_749 P C) (ec74239_3176_1_559 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_736 ec74239_3176_1_748) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1289 P C (ec74239_3176_1_1270 P C)

theorem ec74239_3176_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P))) (Nat.add ec74239_3176_1_740 ec74239_3176_1_741) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1283 P C (ec74239_3176_1_1275 P C)

theorem ec74239_3176_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_749 P C) ec74239_3176_1_734 → @Eq.{1} Real (ec74239_3176_1_749 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_851 ec74239_3176_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P)) (ec74239_3176_1_749 P C) ec74239_3176_1_851 ec74239_3176_1_734 (ec74239_3176_1_1407 P C)

theorem ec74239_3176_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_484 P) (ec74239_3176_1_458 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_752 ec74239_3176_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1267 P C (ec74239_3176_1_1327 P C)

theorem ec74239_3176_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C))) (Nat.add ec74239_3176_1_726 ec74239_3176_1_731) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1296 P C (ec74239_3176_1_1292 P C)

theorem ec74239_3176_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_752 ec74239_3176_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1410 P C (ec74239_3176_1_825 P)

theorem ec74239_3176_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_3176_1_1043 P C) (ec74239_3176_1_614 P C) ec74239_3176_1_723 → @Eq.{1} Real (ec74239_3176_1_614 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_847 ec74239_3176_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1049 P C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C)) (ec74239_3176_1_614 P C) ec74239_3176_1_847 ec74239_3176_1_723 (ec74239_3176_1_1411 P C)

theorem ec74239_3176_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_940) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_940 Bool.false (nat_lit 1599) (ec74239_3176_1_1412 P C)

theorem ec74239_3176_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_941 ec74239_3176_1_928) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_941 ec74239_3176_1_928 Bool.false Bool.false (ec74239_3176_1_1414 P C)

theorem ec74239_3176_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_886 ec74239_3176_1_892) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1332 P C (ec74239_3176_1_1284 P C)

theorem ec74239_3176_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real ec74239_3176_1_36 ec74239_3176_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_722 ec74239_3176_1_696) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1312 P C (ec74239_3176_1_1323 P C)

theorem ec74239_3176_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_722 ec74239_3176_1_696) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1417 P C ec74239_3176_1_137

theorem ec74239_3176_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_322 P) (ec74239_3176_1_109 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_716 ec74239_3176_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1320 P C (ec74239_3176_1_1317 P C)

theorem ec74239_3176_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_716 ec74239_3176_1_699) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1419 P C (ec74239_3176_1_262 P)

theorem ec74239_3176_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 314572793599)) ec74239_3176_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_839 Bool.false (nat_lit 314572793599) (ec74239_3176_1_1418 P C)

theorem ec74239_3176_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1048575999)) ec74239_3176_1_840) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_840 Bool.false (nat_lit 1048575999) (ec74239_3176_1_1420 P C)

theorem ec74239_3176_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_841 ec74239_3176_1_835) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_841 ec74239_3176_1_835 Bool.false Bool.false (ec74239_3176_1_1421 P C)

theorem ec74239_3176_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_842 ec74239_3176_1_867) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_842 ec74239_3176_1_867 Bool.false Bool.false (ec74239_3176_1_1422 P C)

theorem ec74239_3176_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_640 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_313 P) (ec74239_3176_1_503 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_870 ec74239_3176_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1384 P C (ec74239_3176_1_1277 P C)

theorem ec74239_3176_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_528 P) (ec74239_3176_1_451 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_659 ec74239_3176_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1372 P C (ec74239_3176_1_1294 P C)

theorem ec74239_3176_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_659 ec74239_3176_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1426 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec74239_3176_1_514 P) (ec74239_3176_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec74239_3176_1_84 P) (ec74239_3176_1_433 P) (ec74239_3176_1_332 P) (ec74239_3176_1_514 P) (ec74239_3176_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec74239_3176_1_231 P (ec74239_3176_1_433 P)) (ec74239_3176_1_514 P) (ec74239_3176_1_607 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_3176_1_84 P) (ec74239_3176_1_433 P) (ec74239_3176_1_299 P) (ec74239_3176_1_525 P) (ec74239_3176_1_607 P) (ec74239_3176_1_98 P) (ec74239_3176_1_447 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec74239_3176_1_84 P) ec74239_3176_1_83 (ec74239_3176_1_525 P) (ec74239_3176_1_525 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec74239_3176_1_525 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec74239_3176_1_433 P) (ec74239_3176_1_84 P) (ec74239_3176_1_525 P) (ec74239_3176_1_299 P) (ec74239_3176_1_607 P) (ec74239_3176_1_447 P) (ec74239_3176_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec74239_3176_1_84 P) (ec74239_3176_1_525 P) ec74239_3176_1_83 (ec74239_3176_1_525 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec74239_3176_1_525 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec74239_3176_1_434 P)) (ec74239_3176_1_720 P)))

theorem ec74239_3176_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_896 ec74239_3176_1_865) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1272 P C (ec74239_3176_1_1396 P C)

theorem ec74239_3176_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 1599)) ec74239_3176_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_829 Bool.false (nat_lit 1599) (ec74239_3176_1_1428 P C)

theorem ec74239_3176_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_973 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_965 ec74239_3176_1_973) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_965 ec74239_3176_1_973 Bool.false Bool.false (ec74239_3176_1_1430 P C)

theorem ec74239_3176_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (ec74239_3176_1_309 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_682 ec74239_3176_1_684) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1349 P C (ec74239_3176_1_1336 P C)

theorem ec74239_3176_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_682 ec74239_3176_1_684) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1437 P C (ec74239_3176_1_35 P)

theorem ec74239_3176_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 15999)) ec74239_3176_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_822 Bool.false (nat_lit 15999) (ec74239_3176_1_1438 P C)

theorem ec74239_3176_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_559 P C) (ec74239_3176_1_535 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_747 ec74239_3176_1_852) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1273 P C (ec74239_3176_1_1405 P C)

theorem ec74239_3176_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_451 P) (ec74239_3176_1_161 P (ec74239_3176_1_343 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_875 ec74239_3176_1_657) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1362 P C (ec74239_3176_1_1363 P C)

theorem ec74239_3176_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_749 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_640 P C) (ec74239_3176_1_441 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_851 ec74239_3176_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1409 P C (ec74239_3176_1_1286 P C)

theorem ec74239_3176_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT ec74239_3176_1_129 ec74239_3176_1_331 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_661 ec74239_3176_1_669) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1383 P C (ec74239_3176_1_1367 P C)

theorem ec74239_3176_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_661 ec74239_3176_1_669) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1458 P C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec74239_3176_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.mul (Nat.succ (nat_lit 62668798676)) ec74239_3176_1_807) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1055 P C ec74239_3176_1_807 Bool.true (nat_lit 62668798676) (ec74239_3176_1_1459 P C)

theorem ec74239_3176_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_824 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_812 ec74239_3176_1_824) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_812 ec74239_3176_1_824 Bool.true Bool.false (ec74239_3176_1_1460 P C)

theorem ec74239_3176_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_861 ec74239_3176_1_874) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1401 P C (ec74239_3176_1_1377 P C)

theorem ec74239_3176_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_991 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_961 ec74239_3176_1_991) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_961 ec74239_3176_1_991 Bool.false Bool.false (ec74239_3176_1_1462 P C)

theorem ec74239_3176_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_3176_1_614 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_3176_1_528 P) (ec74239_3176_1_132 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_847 ec74239_3176_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1413 P C (ec74239_3176_1_1298 P C)

theorem ec74239_3176_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_965 ec74239_3176_1_973) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1433 P C (ec74239_3176_1_1338 P C)

theorem ec74239_3176_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_1009 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1007 ec74239_3176_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_1007 ec74239_3176_1_1009 Bool.false Bool.false (ec74239_3176_1_1465 P C)

theorem ec74239_3176_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_859 ec74239_3176_1_833) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1389 P C (ec74239_3176_1_1431 P C)

theorem ec74239_3176_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_842 ec74239_3176_1_867) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1424 P C (ec74239_3176_1_1400 P C)

theorem ec74239_3176_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) ec74239_3176_1_967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_956 ec74239_3176_1_967) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1057 P C ec74239_3176_1_956 ec74239_3176_1_967 Bool.false Bool.false (ec74239_3176_1_1471 P C)

theorem ec74239_3176_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_21 P C

theorem ec74239_3176_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_280 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_280 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_280 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_280 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_280 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_280 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_280 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_72 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_280 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_72 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_354 P C

theorem ec74239_3176_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_975 P C) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_980 P C

theorem ec74239_3176_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C)) → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_1479 P C) (ec74239_3176_1_542 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C))) ↦ ec74239_3176_1_553 P C (ec74239_3176_1_1479 P C) h

theorem ec74239_3176_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1475 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1479 P C) (ec74239_3176_1_1475 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_1477 P C) (ec74239_3176_1_1479 P C) ((ec74239_3176_1_1476 P C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_3176_1_280 P) (ec74239_3176_1_680 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec74239_3176_1_8 P C)).1) (ec74239_3176_1_1474 P C)) (ec74239_3176_1_1480 P C h)

theorem ec74239_3176_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_280 P) (ec74239_3176_1_72 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_54 P C))) ↦ (ec74239_3176_1_339 P C).1 (ec74239_3176_1_680 P) (ec74239_3176_1_133 P C (ec74239_3176_1_918 P C (ec74239_3176_1_1481 P C h)))

theorem ec74239_3176_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_812 ec74239_3176_1_824) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1461 P C (ec74239_3176_1_1444 P C)

theorem ec74239_3176_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_866 ec74239_3176_1_952) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1393 P C (ec74239_3176_1_1470 P C)

theorem ec74239_3176_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_956 ec74239_3176_1_967) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1472 P C (ec74239_3176_1_1416 P C)

theorem ec74239_3176_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_961 ec74239_3176_1_991) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1463 P C (ec74239_3176_1_1493 P C)

theorem ec74239_3176_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_1043 P C) (Nat.add ec74239_3176_1_1007 ec74239_3176_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_1466 P C (ec74239_3176_1_1497 P C)

end Setup

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


